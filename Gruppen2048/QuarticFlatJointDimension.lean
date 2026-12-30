module

public import Gruppen2048.QuarticFlatJointMatrix

/-! The unnormalized exponent for a joint matrix, including all lifts of the radical rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

open Incidence Module

theorem domain_dim (g : BasisChange d) (C : Covec d) (X : Floor d r) (M : Marks d k) (b : ℕ) :
    finrank F (Domain g C X M b) =
      finrank F (supportSpace g C M) + b*r + k*r + r + finrank F (Coeffs d) + k*finrank F (Coeffs d) := by
  have hh (i : ℕ) : finrank F (Fin i → X.val) = i*r := by
    rw [finrank_pi_fintype]
    simp [X.property]
  unfold Domain Rows
  rw [finrank_prod,finrank_prod,finrank_prod,finrank_prod,finrank_prod,
    hh,hh,X.property,finrank_linearMap,finrank_pi,Fintype.card_fin]
  ring

noncomputable def rank (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k)
    (M : Marks d k) (t : Term k) :=
  finrank F (LinearMap.range (matrix g C X K M t))

def nullity (m r k b R : ℕ) := m*(k+2)+r*(b+1+k)-R

theorem matrix_count (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k)
    (M : Marks d k) (t : Term k) :
    Nat.card (LinearMap.ker (matrix g C X K M t)) *
      2 ^ finrank F (Coeffs d ⧸ supportSpace g C M) =
      2 ^ nullity (finrank F (Coeffs d)) r k t.rows.length (rank g C X K M t) := by
  have he := (matrix g C X K M t).finrank_range_add_finrank_ker
  rw [domain_dim] at he
  have hh := (supportSpace g C M).finrank_quotient_add_finrank
  rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,← pow_add,nullity,rank]
  apply congrArg (2^·)
  have heq : finrank F (Coeffs d)*(k+2) + r*(t.rows.length+1+k) =
      finrank F (LinearMap.range (matrix g C X K M t)) + finrank F (LinearMap.ker (matrix g C X K M t)) +
        finrank F (Coeffs d ⧸ supportSpace g C M) := by
    rw [he]
    rw [show finrank F (supportSpace g C M) + t.rows.length*r + k*r + r +
        finrank F (Coeffs d) + k*finrank F (Coeffs d) + finrank F (Coeffs d ⧸ supportSpace g C M) =
      (finrank F (Coeffs d ⧸ supportSpace g C M) + finrank F (supportSpace g C M)) +
        t.rows.length*r + k*r + r + finrank F (Coeffs d) + k*finrank F (Coeffs d) by ring,hh]
    ring
  omega

end Gruppen2048.Binary.Fourth.Flat.Joint
