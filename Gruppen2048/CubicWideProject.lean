module

public import Gruppen2048.CubicWidePullFixed
public import Gruppen2048.CubicWideLiftSum
public import Gruppen2048.CubicSmallQuotient

/-! A larger middle space adds all its coordinate rows to the movement
system. Projection by the minimal middle space realizes these extra rows
as the components in a subspace of the quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Extension

open Pairing

variable {d e r h : ℕ} {I E : Submodule F (Coeffs d)}

noncomputable def project (I : Submodule F (Coeffs d)) (h : ℕ) :
    Forms d h →ₗ[F] (Vec h →ₗ[F] Coeffs d ⧸ I) where
  toFun a := liftCombine fun j => I.mkQ (Small.slice j a)
  map_add' a b := by
    refine lift_hom_ext fun j => ?_
    rw [LinearMap.add_apply,liftCombine_single,liftCombine_single,liftCombine_single,map_add,map_add]
  map_smul' c a := by
    refine lift_hom_ext fun j => ?_
    rw [LinearMap.smul_apply,liftCombine_single,liftCombine_single,map_smul,map_smul,
      RingHom.id_apply]

theorem project_single (I : Submodule F (Coeffs d)) (a : Forms d h) (j : Fin h) :
    project I h a (Pi.single j 1) = I.mkQ (Small.slice j a) := liftCombine_single _ _

theorem project_onto (I : Submodule F (Coeffs d)) (h : ℕ) :
    Function.Surjective (project I h) := by
  intro X
  choose v hv using fun j : Fin h => I.mkQ_surjective (X (Pi.single j 1))
  let a : Forms d h := fun p j => v j p 0
  have he (j : Fin h) : Small.slice j a = v j :=
    funext fun p => funext fun i => congrArg (v j p) (Subsingleton.elim 0 i)
  refine ⟨a,lift_hom_ext fun j => ?_⟩
  rw [project_single,he,hv]

theorem project_mem (hi : I ≤ E) (a : Forms d h) :
    project I h a ∈ component (E.map I.mkQ) h ↔ ∀ j, Small.slice j a ∈ E := by
  rw [mem_component_iff_forall]
  have eq (j : Fin h) : I.mkQ (Small.slice j a) ∈ E.map I.mkQ ↔ Small.slice j a ∈ E := by
    change Small.slice j a ∈ (E.map I.mkQ).comap I.mkQ ↔ _
    rw [Interval.comap_map I E hi]
  constructor
  · intro hm j
    rw [← eq,← project_single]
    exact hm _
  · intro hm v
    rw [← vec_units v,map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul,Interval.unit_single_id,project_single]
    exact Submodule.smul_mem _ _ ((eq j).mpr (hm j))

theorem middle_movement (D : Datum d e h) (a : Forms d h)
    (ha : ∀ j, Small.slice j a ∈ middleSpace D.s) : a ∈ movement D := by
  choose U hU using fun j => show ∃ u, middleMap D.s u = Small.slice j a from ha j
  let V := LinearMap.pi fun j => toField.comp (U j)
  refine ⟨(V,0),?_⟩
  have he : a = fun p => V (coeff D.s p) := by
    funext p j
    exact (congrArg (fun c : Coeffs d => c p 0) (hU j)).symm
  rw [he]
  apply diag_injective
  funext x
  rw [diag_motionMap]
  simp only [motion,LinearMap.zero_apply,map_zero,add_zero,diag,bil,quad,cross,map_sum,map_smul]

theorem middle_member (D : Datum d e h) (U : Vec e →ₗ[F] Vec h) (j : Fin h) :
    Small.slice j (fun p => U (coeff D.s p)) ∈ middleSpace D.s :=
  ⟨(middleMatchRow j).comp U,rfl⟩

theorem projected_sup (I : Submodule F (Coeffs d)) (h : ℕ)
    (M : Submodule F (Forms d h)) (W : Submodule F (Coeffs d ⧸ I)) :
    ((M.map (project I h)) ⊔ component W h).comap (project I h) =
      M ⊔ (component W h).comap (project I h) := by
  ext x
  rw [Submodule.mem_comap]
  constructor
  · intro hx
    obtain ⟨_,⟨a,ha,rfl⟩,v,hv,he⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr ⟨a,ha,x-a,?_,add_sub_cancel _ _⟩
    rw [Submodule.mem_comap,map_sub,← he,add_sub_cancel_left]
    exact hv
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨_,⟨a,ha,rfl⟩,_,hb,(map_add _ _ _).symm⟩

#print axioms project_mem

end Gruppen2048.Binary.Third.Wide.Extension
