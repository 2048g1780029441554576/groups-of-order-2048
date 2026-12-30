module

public import Gruppen2048.QuarticFlatJointAltMove
public import Gruppen2048.QuarticFlatJointRelate

/-! Reading the symplectic count in an arbitrary basis of the lower rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

variable {H : BasisChange r}

theorem symp_basis (f : Flags g r) (Z : Rows d r) (hz : LinearMap.range Z = f.val.2.val)
    (hu : ∀ z, changeCoeffs g 1 (Z z) = Z (Code.dual H z)) :
    symp f = Nat.card (Symplectic H) := by
  let X := f.val.2
  let T := (chart X).symm.toLinearMap.comp (Z.codRestrict X.val (fun z =>
    hz ▸ LinearMap.mem_range_self Z z))
  have he (z) : axisRows X (T z) = Z z :=
    congrArg Subtype.val ((chart X).apply_symm_apply _)
  have hs : Function.Surjective T := by
    intro z
    have hh : axisRows X z ∈ LinearMap.range Z := by
      rw [hz]
      exact (chart X z).property
    obtain ⟨v,hv⟩ := hh
    exact ⟨v,axis_inj X ((he v).trans hv)⟩
  let A := LinearEquiv.ofBijective T ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  have hh := axis_iff.mp (axis_exists.mp f.property.2.2.2).choose_spec
  unfold symp
  symm
  apply symp_conj A
  intro z
  apply axis_inj X
  rw [← hh]
  exact ((congrArg (changeCoeffs g 1) (he z)).trans (hu z)).trans (he _).symm

theorem symp_move (f f' : Flags g r) (hp : ∀ x, g (P x) = P (g x))
    (hx : ∀ q, advance P q ∈ f'.val.2.val ↔ q ∈ f.val.2.val) : symp f = symp f' := by
  let Z := (advance P).toLinearMap.comp (axisRows f.val.2)
  have hz : LinearMap.range Z = f'.val.2.val := by
    unfold Z
    rw [LinearMap.range_comp,axis_range]
    apply le_antisymm
    · rintro _ ⟨q,hq,rfl⟩
      exact (hx q).mpr hq
    intro q hq
    obtain ⟨q,rfl⟩ := (advance P).surjective q
    exact ⟨q,(hx _).mp hq,rfl⟩
  symm
  apply symp_basis f' Z hz (H := (axis_exists.mp f.property.2.2.2).choose)
  intro z
  change changeCoeffs g 1 (advance P _) = advance P _
  rw [advance_comm hp,axis_iff.mp (axis_exists.mp f.property.2.2.2).choose_spec]

end Gruppen2048.Binary.Fourth.Flat.Joint
