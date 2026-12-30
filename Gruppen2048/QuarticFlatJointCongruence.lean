module

public import Gruppen2048.QuarticFlatJointAction

/-! Characterization and uniqueness of the radical action modulo the lower rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

def Congruent (g : BasisChange d) (X : Floor d r) (Q : Rows d k) (K : BasisChange k) :=
  ∀ z, changeCoeffs g 1 (Q z) - Q (Code.dual K z) ∈ X.val

theorem row_difference (g : BasisChange d) (K : BasisChange k) (Q : Rows d k) (z v) :
    Scalar.value (changeCoeffs g 1 (Q z) - Q (Code.dual K z)) (g v) =
    dualVec k (Code.dual K z) (read Q (g v) - K (read Q v)) := by
  rw [Scalar.sub,change_value,read_value,read_value,map_sub,dual_value,dual_value,
    LinearEquiv.symm_apply_apply,Pairing.deltaWords_sub_eq_add,
    Pairing.deltaWords_sub_eq_add,add_comm]

theorem row_iff (ha : AxisMove g X H) : Congruent g X Q K ↔ ∃ S, RowMove g X Q S K := by
  constructor
  · intro h
    let z := fun i : Fin k => (Code.dual K).symm (unit i)
    let w := fun i => (⟨_,h (z i)⟩ : X.val)
    let l := fun i => (axisEquiv X).symm (w i)
    refine ⟨(LinearMap.pi l).comp H.toLinearMap,fun v => ?_⟩
    apply sub_eq_iff_eq_add.mp
    funext i
    have hh := axis_value X (l i) (g v)
    rw [show axisEquiv X (l i) = w i from (axisEquiv X).apply_symm_apply _,ha _] at hh
    have ht := row_difference g K Q (z i) v
    have hu := ht.symm.trans hh
    rw [show Code.dual K (z i) = unit i from (Code.dual K).apply_symm_apply _,dual_unit] at hu
    exact hu
  rintro ⟨S,h⟩ z
  let l := ((dualVec k (Code.dual K z)).comp S).comp H.symm.toLinearMap
  have he : changeCoeffs g 1 (Q z) - Q (Code.dual K z) = (axisEquiv X l).val := by
    apply Scalar.ext
    intro x
    obtain ⟨v,rfl⟩ := g.surjective x
    rw [row_difference,axis_value,ha _,h _,add_sub_cancel_right]
    change _ = dualVec k (Code.dual K z) (S (H.symm (H _)))
    rw [LinearEquiv.symm_apply_apply]
  exact he.symm ▸ (axisEquiv X l).property

theorem Congruent.unique {K' : BasisChange k} (h : Congruent g X Q K)
    (h' : Congruent g X Q K') (hf : Free X Q) : K = K' := by
  apply Code.dual_injective
  apply LinearEquiv.ext
  intro z
  apply sub_eq_zero.mp
  apply hf
  rw [map_sub]
  have hh := X.val.sub_mem (h' z) (h z)
  rwa [sub_sub_sub_cancel_left] at hh

theorem RowMove.unique {S' : Vec r →ₗ[F] Vec k} (h : RowMove g X Q S K)
    (h' : RowMove g X Q S' K) : S = S' := by
  apply LinearMap.ext
  intro x
  funext i
  have he : (coordForm i).comp S = (coordForm i).comp S' :=
    axis_ext X (fun v => congrArg (coordForm i) (add_right_cancel ((h v).symm.trans (h' v))))
  exact LinearMap.congr_fun he x

end Gruppen2048.Binary.Fourth.Flat.Joint
