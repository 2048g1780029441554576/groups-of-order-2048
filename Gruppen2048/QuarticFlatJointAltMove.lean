module

public import Gruppen2048.QuarticFlatJointAlt
public import Gruppen2048.QuarticFlatJointTranspose

/-! Transport of symplectic forms along a conjugacy of dual actions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {r : ℕ} {H H' : BasisChange r}

def pushBil (B : BasisChange r) (D : Bilinear r) : Bilinear r :=
  (Code.pulled B).toLinearMap.comp (D.comp B.symm.toLinearMap)

theorem push_apply (B : BasisChange r) (D : Bilinear r) (x y) :
    pushBil B D x y = D (B.symm x) (B.symm y) := rfl

def pushSymp (B : BasisChange r) (h : ∀ z, H' (B z) = B (H z)) (D : Symplectic H) :
    Symplectic H' := by
  refine ⟨pushBil B D.val,(Code.pulled B).injective.comp (D.property.1.comp B.symm.injective),?_,
    (alt_polar _).mp (fun x => (alt_polar _).mpr D.property.2.2 (B.symm x))⟩
  intro x y
  obtain ⟨x,rfl⟩ := B.surjective x
  obtain ⟨y,rfl⟩ := B.surjective y
  rw [h,h,push_apply,push_apply,B.symm_apply_apply,B.symm_apply_apply,
    B.symm_apply_apply,B.symm_apply_apply,D.property.2.1]

theorem symp_conj (A : BasisChange r) (h : ∀ z, Code.dual H' (A z) = A (Code.dual H z)) :
    Nat.card (Symplectic H) = Nat.card (Symplectic H') := by
  obtain ⟨B,hB⟩ := (Code.contra r).surjective A
  change Code.dual B = A at hB
  have hh : H' * B = B * H := by
    apply (Code.contra r).injective
    rw [map_mul,map_mul]
    change Code.dual H' * Code.dual B = Code.dual B * Code.dual H
    rw [hB]
    exact LinearEquiv.ext h
  have he (z) : H' (B z) = B (H z) := DFunLike.congr_fun hh z
  have hf (z) : H (B.symm z) = B.symm (H' z) := by
    apply B.injective
    rw [← he,B.apply_symm_apply,B.apply_symm_apply]
  apply Nat.card_congr
  refine ⟨pushSymp B he,pushSymp B.symm hf,?_,?_⟩
  · intro D
    refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    change D.val (B.symm (B x)) (B.symm (B y)) = _
    rw [B.symm_apply_apply,B.symm_apply_apply]
  intro D
  refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  change D.val (B (B.symm x)) (B (B.symm y)) = _
  rw [B.apply_symm_apply,B.apply_symm_apply]

end Gruppen2048.Binary.Fourth.Flat.Joint
