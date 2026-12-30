module

public import Gruppen2048.QuarticFlatJointLift
public import Gruppen2048.QuarticFlatJointStable

/-! Reading the quotient action in the dual coordinates of the lower rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

theorem change_value (g : BasisChange d) (q : Coeffs d) (x) :
    Scalar.value (changeCoeffs g 1 q) (g x) = Scalar.value q x := by
  change toField (diag (changeColumns g 1 q) (g x)) = _
  rw [changeColumns_diag]; rfl

theorem dual_value (K : BasisChange k) (v w) :
    dualVec k (Code.dual K v) w = dualVec k v (K.symm w) := by
  obtain ⟨l,rfl⟩ := (Code.coordinates k).surjective v
  rw [Code.dual_apply,dualVec,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem axis_iff :
    AxisMove g X H ↔ ∀ z, changeCoeffs g 1 (axisRows X z) = axisRows X (Code.dual H z) := by
  constructor
  · intro h z
    apply Scalar.ext
    intro x
    obtain ⟨v,rfl⟩ := g.surjective x
    rw [change_value,read_value,read_value,dual_value,h _,LinearEquiv.symm_apply_apply]
  intro h v
  apply H.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext i
  have he := change_value g (axisRows X (unit i)) v
  rw [h,read_value,read_value,dual_value,dual_unit] at he
  exact he

def FloorStable (g : BasisChange d) (X : Floor d r) :=
  ∀ z ∈ X.val, changeCoeffs g 1 z ∈ X.val

theorem axis_unique {H' : BasisChange r} (h : AxisMove g X H) (h' : AxisMove g X H') :
    H = H' := by
  apply Code.dual_injective
  exact LinearEquiv.ext fun z => axis_inj X (((axis_iff.mp h) z).symm.trans ((axis_iff.mp h') z))

theorem axis_exists : FloorStable g X ↔ ∃ H, AxisMove g X H := by
  constructor
  · intro h
    let L := (changeCoeffs g 1).comp (axisRows X)
    let T := (chart X).symm.toLinearMap.comp (L.codRestrict X.val
      (fun z => h _ (chart X z).property))
    have ht (z) : axisRows X (T z) = changeCoeffs g 1 (axisRows X z) :=
      congrArg Subtype.val ((chart X).apply_symm_apply _)
    have hi : Function.Injective T := by
      intro x y he
      apply axis_inj X
      apply Scalar.ext
      intro v
      rw [← change_value g _ v,← change_value g (axisRows X y) v,← ht,← ht,he]
    let B := LinearEquiv.ofBijective T ⟨hi,LinearMap.surjective_of_injective hi⟩
    obtain ⟨H,hH⟩ := (Code.contra r).surjective B
    refine ⟨H,axis_iff.mpr (fun z => ?_)⟩
    change Code.dual H = B at hH
    rw [hH]
    exact (ht z).symm
  rintro ⟨H,h⟩ z hz
  rw [← axis_range] at hz ⊢
  obtain ⟨x,rfl⟩ := hz
  rw [axis_iff.mp h]
  exact LinearMap.mem_range_self _ _

end Gruppen2048.Binary.Fourth.Flat.Joint
