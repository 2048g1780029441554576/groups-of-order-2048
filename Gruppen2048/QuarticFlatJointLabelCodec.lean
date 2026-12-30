module

public import Gruppen2048.QuarticFlatJointRun
public import Gruppen2048.QuarticFlatJointTrimCount
public import Gruppen2048.CubicFoldTransport

/-! Canonical binary coordinates on the full space of marked radical columns. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

def markMap (d k : ℕ) : Marks d k →ₗ[F] Vec (k*(d+1)) where
  toFun M z := targetMap d (M (unit (finProdFinEquiv.symm z).1)) (finProdFinEquiv.symm z).2
  map_add' a b := by funext z; simp
  map_smul' c a := by funext z; simp

theorem markMap_apply (M : Marks d k) (j : Fin k) (p : Fin (d+1)) :
    markMap d k M (finProdFinEquiv (j,p)) = targetMap d (M (unit j)) p := by
  simp only [markMap,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

theorem markMap_inj (d k : ℕ) : Function.Injective (markMap d k) := by
  intro M N h
  have he (j : Fin k) : M (unit j) = N (unit j) := by
    apply targetMap_injective d
    funext p
    rw [← markMap_apply,← markMap_apply,h]
  apply LinearMap.ext
  intro x
  rw [← vec_units x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,he]

noncomputable def targetCodec (d : ℕ) := LinearEquiv.ofBijective (targetMap d) (targetMap_bijective d)

noncomputable def markCodec (d k : ℕ) : Marks d k ≃ₗ[F] Vec (k*(d+1)) :=
  LinearEquiv.ofBijective (markMap d k) ⟨markMap_inj d k,by
    intro v
    let Z (j : Fin k) := (targetCodec d).symm (fun p => v (finProdFinEquiv (j,p)))
    let T : Marks d k := ∑ j : Fin k, (coordForm j).smulRight (Z j)
    have ht (i : Fin k) : T (unit i) = Z i := by
      simp [T,LinearMap.sum_apply,coordForm,unit]
    refine ⟨T,funext fun z => ?_⟩
    obtain ⟨⟨j,p⟩,rfl⟩ := finProdFinEquiv.surjective z
    rw [markMap_apply,ht]
    exact congrFun ((targetCodec d).apply_symm_apply (fun p => v (finProdFinEquiv (j,p)))) p⟩

theorem mark_coord (M : Marks d k) (j : Fin k) (p : Fin (d+1)) :
    markCodec d k M (finProdFinEquiv (j,p)) = targetMap d (M (unit j)) p :=
  markMap_apply M j p

theorem blocks_ok (h : unpack (k*(d+1)) z = markCodec d k M) (j : Fin k) :
    unpack (d+1) (blocks (d+1) k z)[j.val]! = targetMap d (M (unit j)) := by
  funext p
  have hj : j.val < (List.range k).length := by simp
  rw [blocks,map_bang _ hj,getElem!_pos (List.range k) j.val hj,List.getElem_range,unpack_mod_two_pow,
    ← mark_coord,← h,unpack,unpack,Nat.testBit_shiftRight,finProdFinEquiv_apply_val]
  dsimp only
  rw [mul_comm (d+1) j.val,add_comm]

end Gruppen2048.Binary.Fourth.Flat.Joint
