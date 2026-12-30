module

public import Gruppen2048.CubicSmallPack
public import Mathlib.Data.Nat.ModEq

/-! Arithmetic in base 2^(n+1), reserving bit n for comparisons. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

def base (n : ℕ) := 2^(n+1)

theorem base_pos (n : ℕ) : 1 < base n :=
  Nat.one_lt_two_pow (by omega)

def pack (n k : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range k, f i * base n ^ i

variable {n k : ℕ} {f g : ℕ → ℕ}

theorem pack_congr (hf : ∀ i < k, f i = g i) : pack n k f = pack n k g :=
  Finset.sum_congr rfl fun i hi => congrArg (· * base n ^ i) (hf i (Finset.mem_range.mp hi))

theorem pack_cons (n k : ℕ) (f : ℕ → ℕ) :
    pack n (k+1) f = f 0 + base n * pack n k (fun i => f (i+1)) := by
  rw [pack, Finset.sum_range_succ', pack, Finset.mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ, ← mul_assoc, mul_comm _ (base n)]

theorem pack_add (n k : ℕ) (f g : ℕ → ℕ) :
    pack n k f + pack n k g = pack n k (fun i => f i + g i) := by
  simp only [pack, add_mul, Finset.sum_add_distrib]

theorem pack_sub (n : ℕ) (hf : ∀ i < k, g i ≤ f i) :
    pack n k f - pack n k g = pack n k (fun i => f i - g i) := by
  have he : pack n k f = pack n k (fun i => f i - g i) + pack n k g := by
    rw [pack_add]
    exact pack_congr fun i hi => (Nat.sub_add_cancel (hf i hi)).symm
  rw [he, Nat.add_sub_cancel]

theorem pack_mul (n k : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    pack n k f * c = pack n k (fun i => f i * c) := by
  simp only [pack, Finset.sum_mul, mul_right_comm (f _) _ c]

theorem pack_one (n k : ℕ) : ones n k = pack n k (fun _ => 1) := by
  have hb := base_pos n
  have he : base n ^ k = pack n k (fun _ => 1) * (base n - 1) + 1 := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      rw [pack, Finset.sum_range_succ, one_mul, add_mul, pow_succ]
      change _ = pack n k (fun _ => 1) * _ + _ + 1
      rw [add_right_comm, ← ih]
      rw [Nat.mul_sub, mul_one, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]
  rw [ones, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul]
  change (base n ^ k - 1) / (base n - 1) = _
  rw [he, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem pack_sum (n k : ℕ) (f : ℕ → ℕ)
    (h : (∑ i ∈ Finset.range k, f i) < base n - 1) :
    accumulate n (pack n k f) = ∑ i ∈ Finset.range k, f i := by
  have he : base n ≡ 1 [MOD base n - 1] := by
    have hh := base_pos n
    exact (Nat.modEq_iff_dvd' (show 1 ≤ base n by omega)).mpr (dvd_refl _)
      |>.symm
  have hx : pack n k f ≡ ∑ i ∈ Finset.range k, f i [MOD base n - 1] := by
    clear h
    induction k with
    | zero => simp [pack, Nat.ModEq]
    | succ k ih =>
      rw [pack, Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add (by simpa using (he.pow k).mul_left (f k))
  rw [accumulate, Nat.shiftLeft_eq, one_mul]
  exact Eq.trans hx (Nat.mod_eq_of_lt h : _ % (base n - 1) = _)

end Gruppen2048.Binary.Third.Small.Packed
