module

public import Gruppen2048.CubicSmallBatch

/-! A second packed rank test suffices to account for all obstructions. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

open Pairing Wide

theorem affine_double (r : ℕ) (xs : List ℕ) (x : ℕ) :
    2 * linearValue r (x :: xs) = affineValue r xs x + linearValue r xs := by
  have he : values r (x :: xs) = insert (unpack r x) (values r xs) := by
    ext z
    simp [values, or_and_right, exists_or, eq_comm]
  unfold affineValue
  split
  · rename_i h
    rw [linearValue, h, linearValue, two_mul]
  · rename_i h
    have hx : unpack r x ∉ Submodule.span F (values r xs) := by
      intro hx
      apply h
      rw [boundedRank_eq, boundedRank_eq, he, Submodule.span_insert_eq_span hx]
    have hr : boundedRank r (x :: xs) = boundedRank r xs + 1 := by
      rw [boundedRank_eq, boundedRank_eq, he, Submodule.span_insert, sup_comm,
        Submodule.finrank_sup_span_singleton hx]
    have hb := bounded_le r (x :: xs)
    rw [zero_add, linearValue, linearValue, mul_comm, ← pow_succ]
    congr 1
    omega

def affineBatch (n k r : ℕ) (xs : List ℕ) (x : ℕ) :=
  2 * batched n k r (x :: xs) - batched n k r xs

theorem affineBatch_eq {n k r : ℕ} (xs : List (ℕ → ℕ)) (x : ℕ → ℕ)
    (hr : r ≤ n) (hl : xs.length + 1 ≤ n) (hb : ∀ f ∈ xs, ∀ i < k, f i < 2^r)
    (hx : ∀ i < k, x i < 2^r) (hs : k * 2^(xs.length + 1) < base n - 1) :
    affineBatch n k r (xs.map (pack n k)) (pack n k x) =
      ∑ i ∈ Finset.range k, affineValue r (xs.map (fun f => f i)) (x i) := by
  have he : ∀ f ∈ x::xs, ∀ i < k, f i < 2^r := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hx
    · exact hb f hf
  have hs' : k * 2^xs.length < base n - 1 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ xs.length))) hs
  rw [affineBatch, ← List.map_cons, batched_eq (x :: xs) hr hl he hs,
    batched_eq xs hr (by omega) hb hs', Finset.mul_sum]
  simp only [List.map_cons, affine_double, Finset.sum_add_distrib, Nat.add_sub_cancel]

#print axioms affineBatch_eq

end Gruppen2048.Binary.Third.Small.Packed
