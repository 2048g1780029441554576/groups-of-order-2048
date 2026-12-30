module

public import Gruppen2048.PcSymbol
public import Gruppen2048.PcCheck

/-!
Symbolische Gleichungen für eine zentrale Erweiterung. Jedes Paar liefert
eine Kontrolle im Elterncode und eine homogene lineare Gleichung für das
neue Bit. Die Gleichungen für den neuen zentralen Erzeuger entfallen.
-/

@[expose] public section

namespace Gruppen2048.PC

abbrev Tests := List (Sym × Sym)

def schecks (f : Sym → Sym → Sym) : Code → ℕ → List Sym → Tests
  | r :: rs, off, x :: xs =>
    let q := Sym.mk r.sq (2 ^ off)
    let imgs := simages r.images (off+1)
    let lhs := xs.map (f x)
    let rhs := imgs.map (fun v => f (seval f xs v) x)
    (f x x, seval f xs q) :: (lhs.zip rhs ++ schecks f rs (off+(rs.length+1)) xs)
  | _, _, _ => []

def stepTests (r : Row) (rs : Code) (off : ℕ) : Tests :=
  let u := off + (rs.length+1)
  let f := smul rs u
  let imgs := simages r.images (off+1)
  let q := Sym.mk r.sq (2^off)
  let lhs := imgs.map (fun v => f (seval f imgs v) q)
  let rhs := (List.range rs.length).map (fun i => f q ⟨2^i,0⟩)
  (seval f imgs q, q) :: (lhs.zip rhs ++ schecks f rs u imgs)

def extTests : Code → ℕ → Tests
  | [], _ => []
  | r :: rs, off => stepTests r rs off ++ extTests rs (off+(rs.length+1))

namespace Tests

def holds (bits : ℕ) (ps : Tests) : Prop :=
  ∀ p ∈ ps, p.1.base = p.2.base ∧ parity ((p.1.mask ^^^ p.2.mask) &&& bits) = false

theorem pair_iff {a b : Sym} {n : ℕ} (ha : a.base < 2 ^ n) (hb : b.base < 2 ^ n) (bits : ℕ) :
    (a.base = b.base ∧ parity ((a.mask ^^^ b.mask) &&& bits) = false) ↔
      a.value n bits = b.value n bits := by
  rw [Sym.value, Sym.value, parity_mask_xor]
  cases parity (a.mask &&& bits) <;> cases parity (b.mask &&& bits) <;>
    simp <;> omega

@[simp] theorem nil (bits : ℕ) : holds bits [] := by simp [holds]

theorem cons {a b : Sym} {n : ℕ} (ha : a.base < 2 ^ n) (hb : b.base < 2 ^ n)
    (bits : ℕ) (ps : Tests) :
    holds bits ((a,b)::ps) ↔ a.value n bits = b.value n bits ∧ holds bits ps := by
  rw [holds, List.forall_mem_cons, ← pair_iff ha hb]
  rfl

theorem append (bits : ℕ) (ps qs : Tests) :
    holds bits (ps ++ qs) ↔ holds bits ps ∧ holds bits qs := List.forall_mem_append

def values (n bits : ℕ) (xs : List Sym) := xs.map (fun a => a.value n bits)

theorem zip {xs ys : List Sym} {n : ℕ} (hl : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x.base < 2 ^ n) (hy : ∀ y ∈ ys, y.base < 2 ^ n) (bits : ℕ) :
    holds bits (xs.zip ys) ↔ values n bits xs = values n bits ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [values]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rw [List.forall_mem_cons] at hx hy
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [List.zip_cons_cons, cons hx.1 hy.1, ih hl hx.2 hy.2]
      simp only [values, List.map_cons, List.cons.injEq]

theorem simages_bdd {xs : List ℕ} {n : ℕ} (h : ∀ x ∈ xs, x < 2 ^ n) (off : ℕ) :
    ∀ x ∈ simages xs off, x.base < 2 ^ n := by
  have he : ∀ x ∈ (simages xs off).map Sym.base, x < 2 ^ n := by rw [simages_base]; exact h
  exact List.forall_mem_map.mp he

theorem val_map {α : Type} {xs : List α} {n bits : ℕ} {f : α → Sym} {g : α → ℕ}
    (h : ∀ a ∈ xs, (f a).value n bits = g a) : values n bits (xs.map f) = xs.map g := by
  rw [values, List.map_map]
  exact List.map_congr_left h

end Tests

end Gruppen2048.PC
