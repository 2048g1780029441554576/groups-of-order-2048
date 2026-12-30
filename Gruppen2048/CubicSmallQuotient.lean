module

public import Gruppen2048.CubicSmallBlocks
public import Gruppen2048.CubicRawDim

/-! Project each scalar component to the quotient by the middle rows.
This removes the lift variables before the simultaneous elimination. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Wide

variable {d e h m : ℕ}

def slice (j : Fin h) : Forms d h →ₗ[F] Coeffs d where
  toFun a p _ := a p j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_tensor (j : Fin h) (v : Vec h) (c : Coeffs d) :
    slice j (tensor v c) = v j • c := by
  funext p i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact mul_comm _ _

def project (π : Coeffs d →ₗ[F] Vec m) (h : ℕ) :
    Forms d h →ₗ[F] Vec (h*m) where
  toFun a i := π (slice (finProdFinEquiv.symm i).1 a) (finProdFinEquiv.symm i).2
  map_add' a b := by funext i; simp
  map_smul' c a := by funext i; simp

theorem project_apply (π : Coeffs d →ₗ[F] Vec m) (a : Forms d h) (j : Fin h) (p : Fin m) :
    project π h a (finProdFinEquiv (j,p)) = π (slice j a) p := by
  simp only [project, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]

theorem project_surj (π : Coeffs d →ₗ[F] Vec m) (hπ : Function.Surjective π) (h : ℕ) :
    Function.Surjective (project π h) := by
  intro v
  choose c hc using fun j : Fin h => hπ (fun p => v (finProdFinEquiv (j,p)))
  refine ⟨fun q j => c j q 0, ?_⟩
  funext i
  obtain ⟨⟨j,p⟩,rfl⟩ := finProdFinEquiv.surjective i
  have he : slice j (fun q j => c j q 0) = c j := by
    funext q a
    exact congrArg (c j q) (Subsingleton.elim _ _)
  rw [project_apply, he, hc]

theorem kernel_le (A : Datum d e h) (π : Coeffs d →ₗ[F] Vec m)
    (hπ : LinearMap.ker π = middleSpace A.s) : LinearMap.ker (project π h) ≤ movement A := by
  intro a ha
  have hh (j : Fin h) : slice j a ∈ middleSpace A.s := by
    rw [← hπ, LinearMap.mem_ker]
    funext p
    rw [← project_apply, LinearMap.mem_ker.mp ha]
    rfl
  choose U hU using fun j => show ∃ u, middleMap A.s u = slice j a from hh j
  let V := LinearMap.pi fun j => toField.comp (U j)
  refine ⟨(V,0), ?_⟩
  have he : a = fun p => V (coeff A.s p) := by
    funext p j
    exact (congrArg (fun c : Coeffs d => c p 0) (hU j)).symm
  rw [he]
  apply diag_injective
  funext x
  rw [diag_motionMap]
  simp only [motion, LinearMap.zero_apply, map_zero, add_zero, diag, bil, quad, cross,
    map_sum, map_smul]

theorem movement_project (A : Datum d e h) (π : Coeffs d →ₗ[F] Vec m)
    (hπ : LinearMap.ker π = middleSpace A.s) :
    (movement A).map (project π h) = Submodule.span F
      (Set.range fun p : Fin d × Fin e => project π h (shear A p.1 p.2)) := by
  rw [movement_span, Submodule.map_span, Set.image_union, Submodule.span_union,
    ← Set.range_comp, ← Set.range_comp]
  have hz : Submodule.span F (Set.range (project π h ∘
      (fun p : Fin e × Fin h => middleRow A p.1 p.2))) = ⊥ := by
    apply eq_bot_iff.mpr
    rw [Submodule.span_le]
    rintro _ ⟨⟨k,j⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    funext i
    obtain ⟨⟨a,p⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hu : π (middleMap A.s (middleMatchRow k)) = 0 :=
      LinearMap.mem_ker.mp (hπ.symm ▸ LinearMap.mem_range_self _ _)
    rw [Function.comp_apply, project_apply, middleRow, slice_tensor, map_smul, hu, smul_zero]
    rfl
  rw [hz, bot_sup_eq]
  rfl

theorem score_identity (A : Datum d e h) (π : Coeffs d →ₗ[F] Vec m)
    (hs : Function.Surjective π) (hπ : LinearMap.ker π = middleSpace A.s) :
    score A 1 = 2^(h*m - Module.finrank F ((movement A).map (project π h))) := by
  have hd : difference (1 : First d) (1 : First h) = 0 := by
    apply LinearMap.ext
    intro a
    change a - changeColumns 1 1 a = 0
    apply sub_eq_zero.mpr
    apply diag_injective
    funext x
    rw [changeColumns_apply]
    rfl
  have hf : ∃ x : A.space, (1 : A.stabilizer) • x = x := ⟨0, one_smul _ _⟩
  change score A (1 : A.stabilizer).val.1 = _
  rw [Wide.score_eq A 1, term_fixed A 1 hf]
  have he : Wide.system A (1 : A.stabilizer).val.1 (1 : A.stabilizer).val.2.2 = movement A := by
    change LinearMap.range (difference (1 : First d) (1 : First h)) ⊔ _ = _
    rw [hd, LinearMap.range_zero, bot_sup_eq]
  rw [he]
  have hh := Pairing.comap_dim (project π h) ((movement A).map (project π h))
  rw [Submodule.comap_map_eq, sup_eq_left.mpr (kernel_le A π hπ),
    LinearMap.range_eq_top.mpr (project_surj π hs h), sup_top_eq, finrank_top,
    Interval.finrank_vec_frames] at hh
  congr 1
  omega

#print axioms movement_project
#print axioms score_identity

end Gruppen2048.Binary.Third.Small
