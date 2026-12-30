module

public import Gruppen2048.QuarticFlatJointFourier
public import Gruppen2048.CubicPlanePart
public import Gruppen2048.CubicFoldLinearity

/-! Decomposition of the shear space into one factor per radical coordinate. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {fs as us zs ns bs : List ℕ} {x c : ℕ}

open Third.Plane

def single (u : Third.Target d) := Submodule.span F (Set.range (supportAt u))

theorem single_value (u : Third.Target d) (l : Covec d) (x) :
    Scalar.value (supportAt u l) x = l x * (u.2 + u.1 x) := by
  rw [supportAt,Scalar.sub,Scalar.scale,deltaWords_sub_eq_add]
  have he (f g : Covec d) : Scalar.value (productCol f g) x = f x * g x := Scalar.pure f g x
  rw [he,he,Base.Single.scalar_square]
  ring

theorem single_le (C : Covec d) (M : Marks d k) (i : Fin k) :
    single (M (unit i)) ≤ slack C M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  refine ⟨l.smulRight (unit i),fun x _ => ?_⟩
  rw [single_value,LinearMap.smulRight_apply,map_smul,mul_add]
  rfl

theorem product_le (C : Covec d) (M : Marks d k) : products C ≤ slack C M := by
  rintro _ ⟨l,rfl⟩
  refine ⟨0,fun x hx => ?_⟩
  rw [Scalar.pure,hx]
  simp

theorem shear_sum (M : Marks d k) (T : Vec d →ₗ[F] Vec k) (x : Vec d) :
    Scalar.value (∑ i, supportAt (M (unit i)) ((coordForm i).comp T)) x =
      (M (T x)).2 + (M (T x)).1 x := by
  let f : Third.Target d →ₗ[F] F := rowSndForm + rowEvalForm x
  change evalAt x (∑ i, supportAt (M (unit i)) ((coordForm i).comp T)) =
    f (M (T x))
  rw [map_sum]
  conv_rhs => rw [← tensor_sum_unit (T x),map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  exact single_value _ _ _

theorem slack_eq (hc : C ≠ 0) (M : Marks d k) :
    slack C M = products C ⊔ ⨆ i : Fin k, single (M (unit i)) := by
  apply le_antisymm
  · rintro q ⟨T,ht⟩
    let u := fun i => supportAt (M (unit i)) ((coordForm i).comp T)
    refine Submodule.mem_sup.mpr ⟨q - ∑ i, u i,?_,_,?_,sub_add_cancel _ _⟩
    · apply (Scalar.vanish_iff (baseOf C hc) _).mp
      intro x hx
      rw [Scalar.sub,ht x hx,shear_sum,sub_self]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j => single (M (unit j))) i : single (M (unit i)) ≤ _)
      (Submodule.subset_span ⟨_,rfl⟩)
  exact sup_le (product_le _ _) (iSup_le (single_le _ _))

end Gruppen2048.Binary.Fourth.Flat.Joint
