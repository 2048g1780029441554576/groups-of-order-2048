module

public import Gruppen2048.CubicSmallSolve
public import Gruppen2048.CubicWideEval

/-! Scale the packed nullities to recover the exact sum of Wide.linearValue. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

open Pairing Wide

theorem bounded_le (r : ℕ) (xs : List ℕ) : boundedRank r xs ≤ r := by
  rw [boundedRank_eq]
  exact (Submodule.finrank_le _).trans_eq (Interval.finrank_vec_frames _)

theorem count_scale (r : ℕ) (xs : List ℕ) (hb : ∀ x ∈ xs, x < 2^r) :
    count xs * 2^r = linearValue r xs * 2^xs.length := by
  have he : boundedRank r xs = bitRank xs := by
    rw [boundedRank]
    have hm : xs.map (· % 2^r) = xs := by
      trans xs.map id
      · exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hb x hx)
      · exact List.map_id _
    rw [hm]
  have hr := bounded_le r xs
  have hl := rank_le_length xs
  rw [count, linearValue, ← pow_add, ← pow_add]
  congr 1
  omega

variable {n k r : ℕ}

theorem batched_eq (xs : List (ℕ → ℕ)) (hr : r ≤ n) (hl : xs.length ≤ n)
    (hb : ∀ f ∈ xs, ∀ i < k, f i < 2^r) (hs : k * 2^xs.length < base n - 1) :
    batched n k r (xs.map (pack n k)) =
      ∑ i ∈ Finset.range k, linearValue r (xs.map (fun f => f i)) := by
  have ht : (∑ i ∈ Finset.range k, count (xs.map (fun f => f i))) < base n - 1 := by
    apply lt_of_le_of_lt _ hs
    calc
      _ ≤ ∑ _ ∈ Finset.range k, 2^xs.length := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [count, List.length_map]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      _ = _ := by simp
  dsimp only [batched]
  rw [List.length_map, solve_eq xs hl (fun f hf i hi =>
    (hb f hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hr)), pack_sum _ _ _ ht]
  apply Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hw : ∀ x ∈ xs.map (fun f => f i), x < 2^r := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact hb f hf i (Finset.mem_range.mp hi)
  simpa only [List.length_map] using count_scale r _ hw

#print axioms batched_eq

end Gruppen2048.Binary.Third.Small.Packed
