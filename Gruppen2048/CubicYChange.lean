module

public import Gruppen2048.CubicProduct

/-! Der duale Basiswechsel wirkt auf beiden Argumenten der
symmetrischen Bilinearform durch Rückzug. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

theorem scalarEquiv_triv (Z : Vec 1 ≃ₗ[F] Vec 1) (x : Vec 1) : Z x = x := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  have h (u : Vec 1) (h : u ≠ 0) : toField u = 1 := by
    rcases scalar_cases (toField u) with hz | ho
    · exact (h (toField_inj (hz.trans (map_zero toField).symm))).elim
    · exact ho
  exact toField_inj ((h (Z x) (by simpa using hx)).trans (h x hx).symm)

def pullForm (P : Vec d ≃ₗ[F] Vec d) (l : Covec d) : Covec d :=
  l.comp P.symm.toLinearMap

theorem change_productCol (P : Vec d ≃ₗ[F] Vec d) (Z : Vec 1 ≃ₗ[F] Vec 1)
    (l m : Covec d) :
    changeColumns P Z (productCol l m) = productCol (pullForm P l) (pullForm P m) := by
  apply diag_injective
  funext x
  rw [changeColumns_apply,scalarEquiv_triv,diag_productCol,diag_productCol]
  rfl

def changeCoeffs (P : Vec d ≃ₗ[F] Vec d) (Z : Vec 1 ≃ₗ[F] Vec 1) :
    (Pair d → Vec 1) →ₗ[F] (Pair d → Vec 1) where
  toFun := changeColumns P Z
  map_add' := changeColumns_add P Z
  map_smul' c a := by
    rcases scalar_cases c with rfl | rfl
    · simpa only [zero_smul,RingHom.id_apply] using
        (show changeColumns P Z 0 = 0 from map_zero (changeColumnsEquiv P Z))
    · simp

theorem dual_change_iff (P : Vec d ≃ₗ[F] Vec d) (Z : Vec 1 ≃ₗ[F] Vec 1)
    (y : Coval d) :
    (∀ a, y (changeColumns P Z a) = y a) ↔
      ∀ l m, dualForm y (pullForm P l) (pullForm P m) = dualForm y l m := by
  constructor
  · intro h l m
    rw [dualForm_apply,← change_productCol P Z,dualForm_apply,h]
  · intro h
    have hh : y.comp (changeCoeffs P Z) = y := by
      apply dualForm_injective
      apply LinearMap.ext
      intro l
      apply LinearMap.ext
      intro m
      change y (changeColumns P Z (productCol l m)) = _
      rw [change_productCol]
      exact h l m
    exact fun a => LinearMap.congr_fun hh a

end Gruppen2048.Binary.Third
