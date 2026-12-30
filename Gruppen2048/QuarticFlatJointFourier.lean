module

public import Gruppen2048.QuarticFlatJointSlack

/-! A Fourier count of the quotient weight by one extra row-space membership test. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

open Module Incidence

theorem fourier (N : Submodule F (Coeffs d)) (Q : Rows d k) :
    2 ^ k * 2 ^ finrank F (Coeffs d ⧸ (N ⊔ LinearMap.range Q)) =
      Nat.card {x : Vec k // Q x ∈ N} * 2 ^ finrank F (Coeffs d ⧸ N) := by
  let L := N.mkQ.comp Q
  have hh : Nat.card {x : Vec k // Q x ∈ N} = Nat.card (LinearMap.ker L) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    exact (Submodule.Quotient.mk_eq_zero N).symm
  have he : LinearMap.range L = (LinearMap.range Q).map N.mkQ := LinearMap.range_comp _ _
  have h1 := (Submodule.quotientQuotientEquivQuotientSup N (LinearMap.range Q)).finrank_eq
  rw [← he] at h1
  have h2 := (LinearMap.range L).finrank_quotient_add_finrank
  have h3 := L.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h3
  rw [hh,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,← pow_add,← pow_add]
  exact congrArg (2^·) (by omega)

theorem weight_fourier (g : BasisChange d) (C : Covec d) (M : Marks d k) (Q : Rows d k) :
    2 ^ k * weight g C M Q =
      tally (fun _ : {x : Vec k // Q x ∈ supportSpace g C M} =>
        2 ^ finrank F (Coeffs d ⧸ supportSpace g C M)) := by
  rw [tally_const]
  exact fourier _ _

end Gruppen2048.Binary.Fourth.Flat.Joint
