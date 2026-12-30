module
public import Gruppen2048.FlatSStandard

/-! Die 15 Stellen der bereits gezählten Bitfelder kodieren genau
die oberen Dreieckskoeffizienten einer Form. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open Binary Mask
abbrev Bits := Fin (2^15)
abbrev Pos := Fin 15

def colN (n : ℕ) := if n < 1 then 0 else if n < 3 then 1 else if n < 6 then 2 else
  if n < 10 then 3 else 4

def rowN (n : ℕ) := n - colN n * (colN n + 1) / 2

theorem pos_ok : ∀ i j : D, i ≤ j →
    slot i.val j.val < 15 ∧ rowN (slot i.val j.val) = i.val ∧ colN (slot i.val j.val) = j.val := by
  decide +kernel

theorem pair_ok' : ∀ n : Pos, colN n.val < 5 ∧ rowN n.val ≤ colN n.val ∧
    slot (rowN n.val) (colN n.val) = n.val := by decide +kernel

def pos (p : Pair 5) : Pos :=
  ⟨slot p.val.1.val p.val.2.val,(pos_ok _ _ p.property).1⟩

def pair (n : Pos) : Pair 5 :=
  ⟨(⟨rowN n.val,lt_of_le_of_lt (pair_ok' n).2.1 (pair_ok' n).1⟩,
    ⟨colN n.val,(pair_ok' n).1⟩),(pair_ok' n).2.1⟩

def positions : Pos ≃ Pair 5 where
  toFun := pair
  invFun := pos
  left_inv n := Fin.ext (pair_ok' n).2.2
  right_inv p := Subtype.ext (Prod.ext (Fin.ext (pos_ok _ _ p.property).2.1)
    (Fin.ext (pos_ok _ _ p.property).2.2))

def form (a : Bits) : Form := fun p _ => field (a.val.testBit (pos p).val)

theorem form_inj : Function.Injective form := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · have hh := congrFun (congrFun h (pair ⟨k,hk⟩)) 0
    have he : pos (pair ⟨k,hk⟩) = ⟨k,hk⟩ := positions.left_inv _
    simpa only [form,he,to_bool] using congrArg bool hh
  rw [Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 15 ≤ k))),
    Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 15 ≤ k)))]

theorem form_surj : Function.Surjective form := by
  apply ((Nat.bijective_iff_injective_and_card _).mpr ⟨form_inj,?_⟩).2
  simp [Form,Factor.Coeff,Vec,F,Nat.card_eq_fintype_card,
    ← Fintype.card_congr positions,Pos,Bits,ZMod.card]

def mon (x : X) (k : Pos) : Bool := bool (x (pair k).val.1) && bool (x (pair k).val.2)
def weight (a : Bits) (k : Pos) := field (a.val.testBit k.val)
def dot (a : Bits) (s : Pos → Bool) : F := ∑ k, weight a k * field (s k)

theorem val_dot (a : Bits) (x : X) : valQ (form a) x = bool (dot a (mon x)) := by
  change bool ((∑ p : Pair 5, (x p.val.1 * x p.val.2) • form a p) 0) = _
  rw [← Equiv.sum_comp positions,Finset.sum_apply]
  apply congrArg bool
  apply Finset.sum_congr rfl
  intro k _
  change x (pair k).val.1 * x (pair k).val.2 * field (a.val.testBit (pos (pair k)).val) = _
  have hh : pos (pair k) = k := positions.left_inv _
  rw [hh,mon,← bool_mul,to_field,mul_comm]
  rfl

theorem flip_bit (i x k : ℕ) :
    (flipAt i x).testBit k = (x.testBit k ^^ decide (i = k)) := by
  induction i generalizing x k with
  | zero =>
    cases k with
    | zero =>
      simp only [flipAt,Nat.testBit_zero,pow_zero]
      split <;> simp_all <;> omega
    | succ k =>
      rw [Nat.testBit_add_one,Nat.testBit_add_one]
      have he : flipAt 0 x / 2 = x/2 := by
        simp only [flipAt,Nat.testBit_zero,pow_zero]
        split <;> simp_all <;> omega
      simp [he]
  | succ i ih =>
    have hh := Nat.ge_two_pow_of_testBit (x := x) (i := i+1)
    have he : flipAt (i+1) x / 2 = flipAt i (x/2) := by
      simp only [flipAt,Nat.testBit_add_one,pow_succ]
      split <;> omega
    cases k with
    | zero =>
      have hz : flipAt (i+1) x % 2 = x%2 := by
        unfold flipAt
        split
        · rename_i h
          have hx := hh h
          rw [pow_succ] at hx ⊢
          omega
        rw [pow_succ]
        omega
      simp [hz]
    | succ k =>
      rw [Nat.testBit_add_one,Nat.testBit_add_one,he,ih]
      simp

theorem field_add (x y : Bool) : field (x ^^ y) = field x + field y := by
  apply bool_inj
  rw [bool_add,to_bool,to_bool,to_bool]

def ctrl (a : Bits) (j : ℕ) := if j < 15 then a.val.testBit j else true

theorem gate_weight (a : Bits) (i j : ℕ) (k : Pos) :
    weight (gate 15 (i,j) a) k = weight a k +
      if i = k.val then field (ctrl a j) else 0 := by
  by_cases hi : i < 15
  · by_cases h : j < 15 ∧ a.val.testBit j = false
    · simp [gate,hi,h.1,h.2,ctrl,field]
    have hc : ctrl a j = true := by unfold ctrl; split <;> simp_all
    simp only [weight,gate,hi,dite_true,h,ite_false,flip_bit,field_add,hc]
    by_cases hk : i = k.val <;> simp [hk,field]
  have hk : i ≠ k.val := fun h => hi (h.symm ▸ k.isLt)
  simp [gate,hi,hk]

end Gruppen2048.Flat.S
