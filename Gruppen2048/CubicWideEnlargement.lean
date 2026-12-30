module

public import Gruppen2048.CubicWideProject

/-! The affine term over an enlarged middle space is exactly the
weight of its image in the quotient by the original middle space. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Restriction

open Extension Pairing

variable {d e r h : ℕ} {A : Datum d r h} {D : Datum d e h}
variable (R : Restriction A D)

include R in
theorem movement_le : movement A ≤ movement D := by
  obtain ⟨J,hJ⟩ := R.section_exists
  rintro _ ⟨⟨U,T⟩,rfl⟩
  refine ⟨(U.comp R.L,J.comp T),diag_injective ?_⟩
  funext x
  rw [diag_motionMap,diag_motionMap]
  simp only [motion,LinearMap.comp_apply,R.square_eq,R.action_eq,R.quad_eq,hJ]

include R in
theorem movement_eq (I : Submodule F (Coeffs d)) (hi : I ≤ middleSpace D.s) :
    movement D =
      movement A ⊔ (component ((middleSpace D.s).map I.mkQ) h).comap (project I h) := by
  refine le_antisymm ?_ (sup_le R.movement_le ?_)
  · rintro _ ⟨⟨U,T⟩,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,LinearMap.mem_range_self _ (0,R.L.comp T),
      fun p => U (coeff D.s p),?_,?_⟩
    · rw [Submodule.mem_comap,project_mem hi]
      exact middle_member D U
    · apply diag_injective
      funext x
      rw [diag_add,diag_motionMap,diag_motionMap]
      have he : diag (fun p => U (coeff D.s p)) x = U (quad D.s x) := by
        simp only [diag,bil,quad,cross,map_sum,map_smul]
      simp only [he,motion,LinearMap.zero_apply,zero_add,LinearMap.comp_apply,
        R.square_eq,R.action_eq,add_comm]
  · intro a ha
    exact middle_movement D a ((project_mem hi a).mp ha)

include R in
theorem system_eq (I : Submodule F (Coeffs d)) (hi : I ≤ middleSpace D.s)
    (P : First d) (Z : First h) :
    Wide.system D P Z = (((Wide.system A P Z).map (project I h)) ⊔
      component ((middleSpace D.s).map I.mkQ) h).comap (project I h) := by
  rw [projected_sup,Wide.system,Wide.system,R.movement_eq I hi,sup_assoc]

include R in
theorem term_eq (g : A.stabilizer) (k : D.stabilizer)
    (hp : g.val.1 = k.val.1) (hz : g.val.2.2 = k.val.2.2)
    (hf : ∃ x : A.space, g • x = x) (I : Submodule F (Coeffs d)) (hi : I ≤ middleSpace D.s) :
    D.term k = Extension.weight ((Wide.system A g.val.1 g.val.2.2).map (project I h))
      ((middleSpace D.s).map I.mkQ) := by
  rw [term_fixed D k (R.fixed g k hp hz hf),← hp,← hz,R.system_eq I hi,Extension.weight]
  let M := (Wide.system A g.val.1 g.val.2.2).map (project I h) ⊔
    component ((middleSpace D.s).map I.mkQ) h
  have he := comap_dim (project I h) M
  rw [LinearMap.range_eq_top.mpr (project_onto I h),sup_top_eq,finrank_top] at he
  change 2 ^ (Module.finrank F (Forms d h) - Module.finrank F (M.comap (project I h))) =
    2 ^ (Module.finrank F (Vec h →ₗ[F] Coeffs d ⧸ I) - Module.finrank F M)
  congr 1
  omega

#print axioms term_eq

end Gruppen2048.Binary.Third.Wide.Restriction
