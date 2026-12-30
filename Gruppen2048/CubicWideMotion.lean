module

public import Gruppen2048.CubicWideCodec

/-! Generators for the two parts of the motion space. Each shear is
a single column with all last-layer entries, using the same middle vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e h : ℕ}

def matrixUnit (i : Fin d) (k : Fin e) : Vec d →ₗ[F] Vec e :=
  (coordForm i).smulRight (unit k)

theorem matrix_expansion (L : Vec d →ₗ[F] Vec e) :
    L = ∑ i, ∑ k, L (unit i) k • matrixUnit i k := by
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← vec_units x,map_sum]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,LinearMap.sum_apply]
  conv_lhs => rw [← vec_units (L (unit i)),Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact smul_comm (x i) (L (unit i) k) (unit k)

def monomial (i l : Fin d) : Coeffs d :=
  productCol (coordForm i) (coordForm l)

theorem diag_monomial (i l : Fin d) (v : Vec h) (x : Vec d) :
    diag (tensor v (monomial i l)) x = (x i * x l) • v := by
  rw [diag_tensor,monomial,diag_productCol]
  rfl

theorem diag_sum {n : ℕ} (a : Fin n → Forms d h) (x : Vec d) :
    diag (∑ i, a i) x = ∑ i, diag (a i) x := by
  simp only [diag,bil,Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_comm

variable (A : Datum d e h)

def middleRow (k : Fin e) (j : Fin h) : Forms d h :=
  tensor (unit j) (middleMap A.s (middleMatchRow k))

def shear (i : Fin d) (k : Fin e) : Forms d h :=
  tensor (A.S (unit k)) (monomial i i) +
    ∑ l, tensor (A.B (unit l) (unit k)) (monomial i l)

theorem motion_row (k : Fin e) (j : Fin h) :
    motionMap A.s A.S A.B (matrixUnit k j,0) = middleRow A k j := by
  apply diag_injective
  funext x
  rw [diag_motionMap,middleRow,diag_tensor,middle_diag,motion,LinearMap.zero_apply,map_zero,map_zero,
    add_zero,add_zero]
  rfl

theorem motion_shear (i : Fin d) (k : Fin e) :
    motionMap A.s A.S A.B (0,matrixUnit i k) = shear A i k := by
  apply diag_injective
  funext x
  rw [diag_motionMap,shear,diag_add,diag_monomial,diag_sum,motion,LinearMap.zero_apply,zero_add]
  change A.S (x i • unit k) + A.B x (x i • unit k) = _
  have hx : x i * x i = x i := by rcases scalar_cases (x i) with h | h <;> simp [h]
  rw [map_smul,map_smul,hx]
  congr 1
  conv_lhs => arg 2; arg 1; rw [← vec_units x,map_sum]
  rw [LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [diag_monomial,map_smul,LinearMap.smul_apply,smul_smul]

theorem movement_span :
    movement A = Submodule.span F
      (Set.range (fun p : Fin e × Fin h => middleRow A p.1 p.2) ∪
       Set.range (fun p : Fin d × Fin e => shear A p.1 p.2)) := by
  apply le_antisymm
  · rintro _ ⟨⟨U,T⟩,rfl⟩
    have hu : (U,(0 : Vec d →ₗ[F] Vec e)) =
        ∑ k, ∑ j, U (unit k) j • (matrixUnit k j,(0 : Vec d →ₗ[F] Vec e)) := by
      apply Prod.ext
      · simpa [Prod.fst_sum] using matrix_expansion U
      · simp [Prod.snd_sum]
    have ht : ((0 : Vec e →ₗ[F] Vec h),T) =
        ∑ i, ∑ k, T (unit i) k • ((0 : Vec e →ₗ[F] Vec h),matrixUnit i k) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simpa [Prod.snd_sum] using matrix_expansion T
    rw [show (U,T) = (U,0)+(0,T) by simp,hu,ht,map_add,map_sum,map_sum]
    apply Submodule.add_mem
    · refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul,motion_row]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨(k,j),rfl⟩))
    · refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul,motion_shear]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(i,k),rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ (⟨⟨k,j⟩,rfl⟩|⟨⟨i,k⟩,rfl⟩)
    · exact ⟨_,motion_row A k j⟩
    · exact ⟨_,motion_shear A i k⟩

#print axioms movement_span

end Gruppen2048.Binary.Third.Wide
