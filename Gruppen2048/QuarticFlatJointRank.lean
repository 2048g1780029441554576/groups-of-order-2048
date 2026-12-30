module

public import Gruppen2048.QuarticFlatJointKernel
public import Gruppen2048.QuarticFlatJointDimension

/-! The exact contribution of a marked system as a difference of sums of powers of two. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

open Incidence Module

noncomputable def rankSum (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k)
    (M : Marks d k) (xs : List (Term k)) :=
  (xs.map fun t => t.coeff * 2 ^ nullity (finrank F (Coeffs d)) r k t.rows.length
    (rank g C X K M t)).sum

theorem filtered_eq {C : Covec d} (hc : C ≠ 0) (g : BasisChange d) (X : Floor d r)
    (K : BasisChange k) (M : Marks d k) (xs : List (Term k)) :
    filtered g C X K M xs = rankSum g C X K M xs := by
  unfold filtered countTerms rankSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change t.coeff * (Nat.card (Accepted g C X K M t) * _) = _
  rw [term_card hc,matrix_count]

theorem contribution_eq {C : Covec d} (hc : C ≠ 0) {pos neg : List (Term k)} (s : Sieve K pos neg)
    (h : X.val ≤ LinearMap.range (Pairing.pureLinear C)) (hs : FloorStable g X) (M : Marks d k) :
    contribution g C X K M = (rankSum g C X K M pos - rankSum g C X K M neg) / 2^k := by
  rw [← filtered_eq hc,← filtered_eq hc,sieve_rows s h hs,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]

set_option Elab.async false in
#print axioms contribution_eq

end Gruppen2048.Binary.Fourth.Flat.Joint
