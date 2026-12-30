module

public import Gruppen2048.CubicFoldMatrix
public import Gruppen2048.CubicCoeffWords
public import Gruppen2048.CubicDeltaWords

/-! Die d Koordinaten einer Linearform und das zusätzliche Skalarbit.
Die Koeffizienten eines Feldes werden in Monomreihenfolge ausgelesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ} {ps : Places}

def targetMap (d : ℕ) : Target d →ₗ[F] Vec (d+1) where
  toFun t i := if h : i.val < d then t.1 (unit ⟨i.val,h⟩) else t.2
  map_add' u v := by
    funext i
    rw [Pi.add_apply]
    split <;> rfl
  map_smul' c u := by
    funext i
    rw [Pi.smul_apply]
    split <;> rfl

theorem targetMap_lo (u : Target d) (i : Fin d) :
    targetMap d u i.castSucc = u.1 (unit i) := by
  simp [targetMap,i.isLt]

theorem targetMap_hi (u : Target d) :
    targetMap d u (Fin.last d) = u.2 := by simp [targetMap]

theorem targetMap_injective (d : ℕ) : Function.Injective (targetMap d) := by
  intro u v h
  refine Prod.ext (LinearMap.ext fun x => ?_) ?_
  · rw [array_unit_sum x,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,map_smul,← targetMap_lo,← targetMap_lo,h]
  · rw [← targetMap_hi,← targetMap_hi,h]

noncomputable def arrayPack (hp : GoodPlaces d m ps) :
    ArrayQ d →ₗ[F] Vec (m*(d+1)) where
  toFun a z := targetMap d (a (placesEquiv hp (finProdFinEquiv.symm z).1))
    (finProdFinEquiv.symm z).2
  map_add' a b := by funext z; simp
  map_smul' c a := by funext z; simp

theorem arrayPack_apply (hp : GoodPlaces d m ps) (a : ArrayQ d)
    (j : Fin m) (p : Fin (d+1)) :
    arrayPack hp a (finProdFinEquiv (j,p)) = targetMap d (a (placesEquiv hp j)) p := by
  simp only [arrayPack,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

theorem arrayPack_injective (hp : GoodPlaces d m ps) :
    Function.Injective (arrayPack hp) := by
  intro a b h
  funext t
  obtain ⟨j,rfl⟩ := (placesEquiv hp).surjective t
  apply targetMap_injective d
  funext p
  rw [← arrayPack_apply,← arrayPack_apply,h]

theorem shiftBasis_eq (hp : GoodPlaces d m ps) (p : Fin m) :
    shiftBasis (placesEquiv hp p) = (coeffCodec hp).symm (unit p) := by
  apply (coeffCodec hp).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  rw [coeffCodec_apply]
  by_cases h : p = j
  · subst j
    rw [shiftBasis_self]
    change (1 : F) = if p = p then 1 else 0
    simp
  · rw [shiftBasis_ne _ _ (fun he => h ((placesEquiv hp).injective he.symm)),map_zero]
    exact (ite_eq_right h).symm

theorem shifted_single (hp : GoodPlaces d m ps) (P : First d)
    {fs : List ℕ} (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (p : Fin m) (b : Target d) (a : ArrayQ d)
    (ha : ∀ t, a t = if t = placesEquiv hp p then b else 0) (j : Fin m) :
    shiftedArray P a (placesEquiv hp j) =
      unpack m fs[p.val]! j • pullPair P b := by
  rw [shiftedArray_apply,Fintype.sum_eq_single (placesEquiv hp p)]
  · rw [ha,ite_eq_left rfl,shiftBasis_eq,← coeffCodec_apply,hf.2.2 p]
  · intro t ht
    rw [ha,ite_eq_right ht,map_zero,smul_zero]

end Gruppen2048.Binary.Third.Pairing.Fold
