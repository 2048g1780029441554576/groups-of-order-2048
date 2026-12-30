module

public import Gruppen2048.PcExtendBits
public import Gruppen2048.PcLaw

/-!
# Relationswerte für zentrale Erweiterungen

Die Liste enthält in jeder Zeile zuerst den Quadratwert, dann die
Konjugationswerte. Jeder Eintrag ist die linke Seite der Relation
multipliziert mit der Inversen der rechten Seite. Erfüllte Relationen
liefern daher die Eins. Bei einem Lift ist die Reihenfolge der Einträge
genau die Reihenfolge der Bits in der Kodierung.
-/

@[expose] public section

namespace Gruppen2048.PC

def relValues {G : Type} [Group G] : Code → List G → List G
  | r :: rs, x :: xs =>
    (x^2 * (word xs r.sq)⁻¹) ::
      (List.zipWith (fun y a => (x*y*x⁻¹) * (word xs a)⁻¹) xs r.images ++ relValues rs xs)
  | _, _ => []

def pads {G : Type} [Group G] (z : G) (b n : ℕ) : List G :=
  (List.range n).map fun i => if b.testBit i then z else 1

variable {G H : Type} [Group G] [Group H] {rs : Code} {ys : List G} {z : G} {b : ℕ}

theorem relValues_length (hb : Bounded rs) (hlen : ys.length = rs.length) :
    (relValues rs ys).length = liftSize rs := by
  induction rs generalizing ys with
  | nil => simp [relValues, liftSize]
  | cons r rs ih =>
    cases ys with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [relValues, List.length_cons, List.length_append, List.length_zipWith, ih hb.1 hlen,
        liftSize, hlen, hb.2.1, min_self]
      omega

theorem relValues_map (π : G →* H) (rs : Code) (ys : List G) :
    (relValues rs ys).map π = relValues rs (ys.map π) := by
  induction rs generalizing ys with
  | nil => simp [relValues]
  | cons r rs ih =>
    cases ys with
    | nil => rfl
    | cons x xs =>
      simp only [relValues, List.map_cons, List.map_append, List.map_zipWith,
        List.zipWith_map_left, map_mul, map_inv, map_pow, word_map, ih]

@[simp] theorem pads_length (z : G) (b n : ℕ) : (pads z b n).length = n := by
  simp [pads]

theorem pads_map (π : G →* H) (z : G) (b n : ℕ) :
    (pads z b n).map π = pads (π z) b n := by
  simp only [pads, List.map_map, Function.comp_def, apply_ite π, map_one]

theorem pads_succ (z : G) (b n : ℕ) :
    pads z b (n + 1) = (if b.testBit 0 then z else 1) :: pads z (b >>> 1) n := by
  simp only [pads, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
    Nat.testBit_shiftRight, Nat.one_add]

theorem pads_add (z : G) (b m n : ℕ) :
    pads z b (m + n) = pads z b m ++ pads z (b >>> m) n := by
  simp only [pads, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.testBit_shiftRight]

open Extension

private theorem rel_put_iff (xs : List G) (z g : G) (n a b : ℕ)
    (hlen : xs.length = n) (ha : a < 2 ^ n) :
    g = word (xs ++ [z]) (putWord n a b) ↔
      g * (word xs a)⁻¹ = if b.testBit 0 then z else 1 := by
  subst n
  obtain ⟨hl,hh⟩ := append_word xs z a ha
  rw [mul_inv_eq_iff_eq_mul]
  cases h : b.testBit 0 <;> simp [putWord,h,hl,hh]

private theorem rel_images_iff (xs : List G) (x z : G) (hc : z ∈ Subgroup.center G)
    (n : ℕ) (hlen : xs.length = n) (ys : List G) (as : List ℕ) (b : ℕ)
    (hl : ys.length = as.length) (ha : ∀ a ∈ as, a < 2 ^ n) :
    (ys ++ [z]).map (fun y => x * y * x⁻¹) =
      (putImages n as b).map (word (xs ++ [z])) ↔
      List.zipWith (fun y a => (x*y*x⁻¹) * (word xs a)⁻¹) ys as = pads z b as.length := by
  induction as generalizing ys b with
  | nil =>
    have hz : x * z * x⁻¹ = z :=
      (show Commute x z from Subgroup.mem_center_iff.mp hc x).mul_inv_cancel
    have hy : ys = [] := by simpa using hl
    simp [hy,putImages,← hlen,hz,append_last,pads]
  | cons a as ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rw [List.forall_mem_cons] at ha
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [List.cons_append, List.map_cons, putImages, List.map_cons, List.cons.injEq,
        rel_put_iff xs z _ _ _ _ hlen ha.1, ih ys _ hl ha.2,
        List.zipWith_cons_cons, List.length_cons, pads_succ, List.cons.injEq]

omit [Group G] in
private theorem split_values {as bs cs ds : List G} (hl : as.length = bs.length) :
    as ++ cs = bs ++ ds ↔ as = bs ∧ cs = ds := by
  constructor
  · exact fun h => List.append_inj h hl
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Eine zentrale Involution realisiert die angehobenen Relationen genau
bei der durch die Relationswerte vorgeschriebenen Bitbelegung. -/
theorem relValues_iff (hb : Bounded rs) (hlen : ys.length = rs.length)
    (hz : z^2 = 1) (hc : z ∈ Subgroup.center G) :
    Relations (liftCode rs b) (ys ++ [z]) ↔ relValues rs ys = pads z b (liftSize rs) := by
  induction rs generalizing ys b with
  | nil =>
    have hy : ys = [] := by simpa using hlen
    simp [hy,liftCode,Relations,word,hz,relValues,pads,liftSize]
  | cons r rs ih =>
    cases ys with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hl := hlen.trans hb.2.1.symm
      rw [liftCode, List.cons_append, Relations, relValues, liftSize,
        Nat.add_comm (liftSize rs), pads_add, pads_succ, List.cons_append, List.cons.injEq]
      simp only [putRow]
      rw [ih hb.1 hlen, rel_put_iff xs z _ _ _ _ hlen hb.2.2.1,
        rel_images_iff xs x z hc _ hlen _ _ _ hl hb.2.2.2, split_values (by
          rw [List.length_zipWith, pads_length, hl, min_self])]
      exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

end Gruppen2048.PC
