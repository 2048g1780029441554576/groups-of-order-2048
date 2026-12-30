module

public import Gruppen2048.LayerSeed

/-! Quadratisch freie Monome über dem Zweierkörper. Ein Monom wird
durch die Bitmenge seiner Variablen dargestellt. Der Prüfer sortiert
die Summanden und streicht Paare gleicher Monome. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF

open Third

abbrev Poly := List ℕ
abbrev Wires (d : ℕ) := Fin d → Poly

def atom (i : ℕ) : Poly := [2^i]
def times (p q : Poly) : Poly := p.flatMap fun i => q.map fun j => i ||| j

def fuse : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | n+1, i::p, j::q =>
    if i = j then fuse n p q else
    if i < j then i :: fuse n p (j::q) else j :: fuse n (i::p) q

def pass : List Poly → List Poly
  | [] => []
  | [p] => [p]
  | p::q::ps => fuse 65536 p q :: pass ps

def collect : ℕ → List Poly → Poly
  | 0, ps => ps.flatten
  | _+1, [] => []
  | _+1, [p] => p
  | n+1, p::q::ps => collect n (pass (p::q::ps))

def cancel (n : ℕ) (p : Poly) := collect n (p.map fun i => [i])

def vanish (p : Poly) := (cancel 16 p).isEmpty

variable {n d : ℕ} (x : Vec n)

def mon (m : ℕ) : F := ∏ i : Fin n, if m.testBit i.val then x i else 1
def ev (p : Poly) : F := (p.map (mon x)).sum
def read (v : Wires d) : Vec d := fun i => ev x (v i)

theorem mon_or (i j : ℕ) : mon x (i ||| j) = mon x i * mon x j := by
  rw [mon,mon,mon,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.testBit_or]
  cases i.testBit k.val <;> cases j.testBit k.val <;> simp [carrier_scalar_idem]

@[simp] theorem ev_atom (i : Fin n) : ev x (atom i.val) = x i := by
  simp only [ev,atom,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mon,
    Nat.testBit_two_pow]
  rw [Fintype.prod_eq_single i]
  · simp
  · intro j hj
    simp [show i.val ≠ j.val from fun he => hj (Fin.ext he.symm)]

@[simp] theorem ev_nil : ev x [] = 0 := rfl
@[simp] theorem ev_one : ev x [0] = 1 := by simp [ev,mon]
@[simp] theorem ev_plus (p q : Poly) : ev x (p++q) = ev x p + ev x q := by
  simp [ev]

@[simp] theorem ev_times (p q : Poly) : ev x (times p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [times]
  | cons i p ih =>
    have he : ev x (q.map fun j => i ||| j) = mon x i * ev x q := by
      simp [ev,Function.comp_def,mon_or,List.sum_map_mul_left]
    change ev x (q.map (fun j => i ||| j) ++ times p q) = ev x ([i]++p) * ev x q
    rw [ev_plus,he,ih,ev_plus,add_mul,show ev x [i] = mon x i from by simp [ev]]

theorem twiceF (v : F) : v+v = 0 := by revert v; decide +kernel

theorem ev_cons (i : ℕ) (p : Poly) : ev x (i::p) = mon x i + ev x p := by simp [ev]

theorem ev_fuse (n : ℕ) (p q : Poly) : ev x (fuse n p q) = ev x p + ev x q := by
  induction n generalizing p q with
  | zero => rw [fuse,ev_plus]
  | succ n ih =>
    cases p with
    | nil => simp [fuse]
    | cons i p =>
      cases q with
      | nil => simp [fuse]
      | cons j q =>
        rw [fuse]
        split
        · subst j
          rw [ih,ev_cons,ev_cons,add_add_add_comm,twiceF,zero_add]
        · split <;> simp only [ev_cons,ih] <;> abel

theorem ev_pass (ps : List Poly) : ev x (pass ps).flatten = ev x ps.flatten := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | p::q::ps =>
    rw [pass,List.flatten_cons,List.flatten_cons,List.flatten_cons,ev_plus,ev_fuse,
      ev_pass ps,ev_plus,ev_plus,add_assoc]

theorem ev_collect (n : ℕ) (ps : List Poly) : ev x (collect n ps) = ev x ps.flatten := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih =>
    match ps with
    | [] => rfl
    | [p] => simp [collect]
    | p::q::ps => rw [collect,ih,ev_pass]

theorem ev_cancel (n : ℕ) (p : Poly) : ev x (cancel n p) = ev x p := by
  rw [cancel,ev_collect]
  induction p with
  | nil => rfl
  | cons i p ih => simp only [List.map_cons,List.flatten_cons,List.cons_append,List.nil_append,ev_cons,ih]

theorem vanish_zero {p : Poly} (h : vanish p = true) : ev x p = 0 := by
  have he : cancel 16 p = [] := List.isEmpty_iff.mp h
  rw [← ev_cancel x 16 p,he,ev_nil]

theorem eq_of_vanish {p q : Poly} (h : vanish (p++q) = true) : ev x p = ev x q := by
  have he := vanish_zero x h
  rw [ev_plus] at he
  exact add_right_cancel (he.trans (twiceF _).symm)

#print axioms eq_of_vanish

end Gruppen2048.Binary.Fourth.Layer.ANF
