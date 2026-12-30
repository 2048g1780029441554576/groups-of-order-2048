module

public import Gruppen2048.CubicSmallBitwise

/-! A packed elimination step implements BitRank.clear on every column. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

open BitRank

variable {n k : ℕ} {f g : ℕ → ℕ}

theorem clear_eq (x y : ℕ) : clear x y = if x ^^^ y ≤ y then x ^^^ y else y := by
  unfold clear
  cases h : Nat.ble y (Nat.xor x y) with
  | false =>
    have hn : ¬ y ≤ x ^^^ y := fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr hle))
    rw [ite_eq_left (Nat.le_of_not_ge hn)]
    rfl
  | true =>
    have hy : y ≤ x ^^^ y := Nat.ble_eq.mp h
    split
    · rename_i hle
      exact le_antisymm hy hle
    · rfl

theorem clear_lt (x : ℕ) {y : ℕ} (hy : y < 2^n) : clear x y < 2^n := by
  rw [clear_eq]
  split <;> omega

theorem select (hf : ∀ i < k, f i < 2^n) (hg : ∀ i < k, g i < base n) :
    pack n k f &&& mask n (pack n k (fun _ => 2^n)) (pack n k g) =
      pack n k (fun i => if 2^n ≤ g i then f i else 0) := by
  have hb (i : ℕ) (_ : i < k) : (if 2^n ≤ g i then 2^n - 1 else 0) < base n := by
    split
    · exact (Nat.sub_le _ _).trans_lt (guard_lt n)
    · exact (Nat.two_pow_pos n).trans (guard_lt n)
  rw [pack_mask hg, pack_and (fun i hi => (hf i hi).trans (guard_lt n)) hb]
  refine pack_congr fun i hi => ?_
  split
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (hf i hi)
  · exact Nat.and_zero _

theorem step_eq (hf : ∀ i < k, f i < 2^n) (hg : ∀ i < k, g i < 2^n) :
    step n (pack n k (fun _ => 2^n)) (pack n k f) (pack n k g) =
      pack n k (fun i => clear (f i) (g i)) := by
  have hx (i) (hi : i < k) := Nat.xor_lt_two_pow (hf i hi) (hg i hi)
  have he (i) (hi : i < k) : 2^n + g i - (f i ^^^ g i) < base n := by
    have := hg i hi
    rw [base, pow_succ]
    omega
  have ht (i) (hi : i < k) :
      (if 2^n ≤ 2^n + g i - (f i ^^^ g i) then f i else 0) < base n := by
    have := (hf i hi).trans (guard_lt n)
    split <;> omega
  dsimp only [step]
  rw [pack_xor (fun i hi => (hf i hi).trans (guard_lt n))
        (fun i hi => (hg i hi).trans (guard_lt n)), pack_add,
      pack_sub n (fun i hi => (hx i hi).le.trans (Nat.le_add_right _ (g i))),
      select hf he, pack_xor (fun i hi => (hg i hi).trans (guard_lt n)) ht]
  refine pack_congr fun i hi => ?_
  have := Nat.two_pow_pos n
  rw [clear_eq]
  split
  · rw [ite_eq_left (by omega), Nat.xor_comm]
  · rw [ite_eq_right (by omega), Nat.xor_zero]

theorem twice_eq (hf : ∀ i < k, f i < 2^n) (hg : ∀ i < k, g i < 2^n) :
    twice n (pack n k (fun _ => 2^n)) (pack n k f) (pack n k g) =
      pack n k (fun i => if f i = 0 then g i + g i else g i) := by
  have he (i) (_ : i < k) : 2^n - f i < base n := (Nat.sub_le _ _).trans_lt (guard_lt n)
  rw [twice, pack_sub n (fun i hi => (hf i hi).le), select hg he, pack_add]
  refine pack_congr fun i hi => ?_
  have := Nat.two_pow_pos n
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), add_zero]

#print axioms step_eq
#print axioms twice_eq

end Gruppen2048.Binary.Third.Small.Packed
