module

public import Gruppen2048.CubicSmallDigits

/-! Bitwise operations and comparisons act independently on the digits. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

variable {n k : ℕ} {f g : ℕ → ℕ}

theorem pack_op (op : ℕ → ℕ → ℕ) (hz : op 0 0 = 0)
    (hm : ∀ a b, op a b % base n = op (a % base n) (b % base n))
    (hd : ∀ a b, op a b / base n = op (a / base n) (b / base n))
    (hf : ∀ i < k, f i < base n) (hg : ∀ i < k, g i < base n) :
    op (pack n k f) (pack n k g) = pack n k (fun i => op (f i) (g i)) := by
  induction k generalizing f g with
  | zero => simp [pack, hz]
  | succ k ih =>
    have hn := (base_pos n).trans' (by decide : 0 < 1)
    rw [pack_cons, pack_cons, pack_cons n k (fun i => op (f i) (g i)),
      ← Nat.mod_add_div (op _ _) (base n), hm, hd,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
      Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.mod_eq_of_lt (hg 0 (by omega)),
      Nat.div_eq_of_lt (hf 0 (by omega)), Nat.div_eq_of_lt (hg 0 (by omega)),
      zero_add, zero_add]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => hf _ (Nat.succ_lt_succ hi)) (fun i hi => hg _ (Nat.succ_lt_succ hi))]

theorem pack_and (hf : ∀ i < k, f i < base n) (hg : ∀ i < k, g i < base n) :
    pack n k f &&& pack n k g = pack n k (fun i => f i &&& g i) :=
  pack_op (· &&& ·) rfl (fun _ _ => Nat.and_mod_two_pow)
    (fun a b => by simp only [base, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]) hf hg

theorem pack_xor (hf : ∀ i < k, f i < base n) (hg : ∀ i < k, g i < base n) :
    pack n k f ^^^ pack n k g = pack n k (fun i => f i ^^^ g i) :=
  pack_op (· ^^^ ·) rfl (fun _ _ => Nat.xor_mod_two_pow)
    (fun a b => by simp only [base, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]) hf hg

theorem guard_lt (n : ℕ) : 2^n < base n := by
  rw [base, pow_succ]
  have := Nat.two_pow_pos n
  omega

theorem pack_mask (hf : ∀ i < k, f i < base n) :
    mask n (pack n k (fun _ => 2^n)) (pack n k f) =
      pack n k (fun i => if 2^n ≤ f i then 2^n - 1 else 0) := by
  let a := fun i => if 2^n ≤ f i then 1 else 0
  have he : pack n k f &&& pack n k (fun _ => 2^n) = pack n k a * 2^n := by
    rw [pack_and hf (fun _ _ => guard_lt n), pack_mul]
    refine pack_congr fun i hi => ?_
    rw [Nat.and_two_pow]
    by_cases h : 2^n ≤ f i
    · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (hf i hi)]
      simp [a, h]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_ge h)]
      simp [a, h]
  dsimp only [mask]
  rw [he, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    pack_mul, pack_sub n (fun i _ => Nat.le_mul_of_pos_right (a i) (Nat.two_pow_pos n))]
  exact pack_congr fun i _ => by by_cases h : 2^n ≤ f i <;> simp [a, h]

#print axioms pack_mask

end Gruppen2048.Binary.Third.Small.Packed
