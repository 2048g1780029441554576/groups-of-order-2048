module

public import Gruppen2048.QuarticFlatJointSieveRows

/-! The linear system for one term of the sieve, with auxiliary variables for every membership condition. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

open Incidence

abbrev Domain (g : BasisChange d) (C : Covec d) (X : Floor d r) (M : Marks d k) (b : ℕ) :=
  ↥(supportSpace g C M) × (Fin b → X.val) × (Fin k → X.val) × X.val × Coeffs d × Rows d k

abbrev Output (d k b : ℕ) :=
  Coeffs d × (Fin b → Coeffs d) × (Fin k → Coeffs d) × Coeffs d × Laws d

noncomputable def defect (g : BasisChange d) (K : BasisChange k) (Q : Rows d k) : Rows d k :=
  (changeCoeffs g 1).comp Q - Q.comp (Code.dual K).toLinearMap

theorem defect_apply (g : BasisChange d) (K : BasisChange k) (Q : Rows d k) (x) :
    defect g K Q x = changeCoeffs g 1 (Q x) - Q (Code.dual K x) := rfl

noncomputable def matrix (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k)
    (M : Marks d k) (t : Term k) :
    Domain g C X M t.rows.length →ₗ[F] Output d k t.rows.length where
  toFun z :=
    let Q := z.2.2.2.2.2
    (Q t.x - z.1.val,
     (fun i => Q (t.rows.get i) - (z.2.1 i).val),
     (fun j => defect g K Q (unit j) - (z.2.2.1 j).val),
     Incidence.shift g (Q (squareVec M) + z.2.2.2.1.val),
     lawMap d (markArray M Q + fixedCol (C,0) z.2.2.2.2.1))
  map_add' u v := by
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_)
      (Prod.ext ?_ ?_)))
    all_goals
      simp only [defect_apply,Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply,LinearMap.add_apply,map_add]
      abel
  map_smul' c z := by
    rcases scalar_cases c with rfl|rfl
    · simp [defect,Incidence.shift]
      exact ⟨rfl,rfl⟩
    simp

theorem congruent_units (g : BasisChange d) (X : Floor d r) (Q : Rows d k) (K : BasisChange k) :
    Congruent g X Q K ↔ ∀ i, defect g K Q (unit i) ∈ X.val := by
  refine ⟨fun h i => h _,fun h z => ?_⟩
  change defect g K Q z ∈ X.val
  rw [← tensor_sum_unit z,map_sum]
  exact X.val.sum_mem fun i _ => by rw [map_smul]; exact X.val.smul_mem _ (h i)

theorem matrix_ker {C : Covec d} {t : Term k} (K : BasisChange k)
    (z : Domain g C X M t.rows.length) :
    z ∈ LinearMap.ker (matrix g C X K M t) ↔
      z.2.2.2.2.2 t.x = z.1.val ∧
      (∀ i, z.2.2.2.2.2 (t.rows.get i) = (z.2.1 i).val) ∧
      (∀ j, defect g K z.2.2.2.2.2 (unit j) = (z.2.2.1 j).val) ∧
      changeCoeffs g 1 (z.2.2.2.2.2 (squareVec M) + z.2.2.2.1.val) =
        z.2.2.2.2.2 (squareVec M) + z.2.2.2.1.val ∧
      lawMap d (markArray M z.2.2.2.2.2 + fixedCol (C,0) z.2.2.2.2.1) = 0 := by
  rw [LinearMap.mem_ker]
  simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq,Prod.zero_eq_mk,sub_eq_zero,
    funext_iff,Pi.zero_apply,Incidence.shift_eq]

end Gruppen2048.Binary.Fourth.Flat.Joint
