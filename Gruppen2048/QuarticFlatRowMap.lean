module

public import Gruppen2048.QuarticFlatLinearSum

/-! The middle row space and the injective multiplication by the nonzero character. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third Third.Pairing

variable {d e : ℕ} (a : Base d e)

def rowMap : Covec e →ₗ[F] Coeffs d where
  toFun l := middleMap a.S (fromField.comp l)
  map_add' x y := by
    change middleMap a.S (fromField.comp (x+y)) = middleMap a.S _ + middleMap a.S _
    rw [← map_add]
    rfl
  map_smul' c x := by
    change middleMap a.S (fromField.comp (c • x)) = c • middleMap a.S _
    rw [← map_smul]
    rfl

theorem row_eval (l : Covec e) (x) : Scalar.value (a.rowMap l) x = l (quad a.S x) := by
  change toField (diag (middleMap a.S (fromField.comp l)) x) = _
  rw [middle_diag]; rfl

theorem row_inj : Function.Injective a.rowMap := by
  intro l m h
  apply tensor_quad_ext a.S
  intro v
  rw [← row_eval,← row_eval,h]

theorem row_space : LinearMap.range a.rowMap = middleSpace a.S := by
  apply le_antisymm
  · rintro _ ⟨l,rfl⟩
    exact ⟨fromField.comp l,rfl⟩
  rintro _ ⟨l,rfl⟩
  refine ⟨toField.comp l,Scalar.ext fun v => ?_⟩
  rw [a.row_eval,Scalar.value,middle_diag]; rfl

theorem pure_inj : Function.Injective (pureLinear a.C) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro l hl
  have he (v) (hv : a.C v = 1) : l v = 0 := by
    have hh := Scalar.pure a.C l v
    rw [LinearMap.mem_ker.mp hl,hv,one_mul,Scalar.value,diag_zero,map_zero] at hh
    exact hh.symm
  obtain ⟨w,_,hw⟩ := a.cosets
  let v := (w 1).2
  have hv : a.C v = 1 := hw 1
  apply (Submodule.mem_bot F).mpr
  apply LinearMap.ext
  intro x
  rcases scalar_cases (a.C x) with h|h
  · have hh := he (x+v) (by rw [map_add,h,hv,zero_add])
    rw [map_add,he _ hv,add_zero] at hh
    exact hh
  exact he x h

theorem divide_rows (l : Covec e) (hv : ∀ x, a.C x = 0 → l (quad a.S x) = 0) :
    a.rowMap l ∈ LinearMap.range (pureLinear a.C) :=
  (Scalar.vanish_iff a _).mp fun x hx => (a.row_eval l x).trans (hv x hx)

theorem pure_rank : Module.finrank F (LinearMap.range (pureLinear a.C)) = d := by
  rw [LinearMap.finrank_range_of_inj a.pure_inj,Subspace.dual_finrank_eq,Module.finrank_pi,
    Fintype.card_fin]

end Gruppen2048.Binary.Fourth.Flat.Base
