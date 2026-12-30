module

public import Gruppen2048.PcSpaceLiftRank
public import Gruppen2048.PcSpaceLiftAverage
public import Gruppen2048.PcSpaceRightTable
public import Gruppen2048.PcSpaceDescent

/-! Die letzten drei Koordinaten und die induzierte Wirkung auf dem Quotienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e n : ℕ} {m : List ℕ} {g : BasisChange (e+3)}

def topThree (e : ℕ) : Vec (e+3) →ₗ[F] Vec 3 where
  toFun x i := x (Fin.natAdd e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem topThree_surjective (e : ℕ) : Function.Surjective (topThree e) := by
  intro x
  refine ⟨joinVec (0 : Vec e) x, funext fun i => ?_⟩
  exact joinVec_right _ _ i

theorem topThree_unpack (e x : ℕ) :
    topThree e (unpack (e+3) x) = unpack 3 (x >>> e) := by
  funext i
  simp [topThree,unpack,Nat.testBit_shiftRight,Nat.add_comm]

theorem topThree_low (e : ℕ) (i : Fin e) :
    topThree e (unit (Fin.castAdd 3 i)) = 0 := by
  funext j
  have hn : Fin.castAdd 3 i ≠ Fin.natAdd e j := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp [topThree,unit,hn,Ne.symm hn]

theorem topThree_high (e : ℕ) (i : Fin 3) :
    topThree e (unit (Fin.natAdd e i)) = unit i := by
  funext j
  simp [topThree,unit]

def topCols (e : ℕ) := (List.range (e+3)).map (fun i => (2^i) >>> e)

theorem topThree_cols (e : ℕ) : ProjectionCols (topThree e) (topCols e) := by
  intro i
  rw [topCols,entry_map_range _ i]
  constructor
  · rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr
    rw [← pow_add,Nat.add_comm 3 e]
    exact Nat.pow_lt_pow_right (by decide) i.isLt
  · rw [← unpack_pow i, topThree_unpack]

def topCut (e : ℕ) (m : List ℕ) :=
  (List.range 3).map (fun i => m[e+i]! >>> e)

def topStable (e : ℕ) (m : List ℕ) :=
  (List.range e).all (fun i => m[i]! >>> e == 0)

theorem topThree_comm (hc : Encodes g m) (hs : topStable e m = true) (x : Vec (e+3)) :
    topThree e (g x) = bitMap 3 (topCut e m) (topThree e x) := by
  suffices h : (topThree e).comp g.toLinearMap = (bitMap 3 (topCut e m)).comp (topThree e) from
    LinearMap.congr_fun h x
  apply columns_ext
  intro j
  change topThree e (g (unit j)) = bitMap 3 (topCut e m) (topThree e (unit j))
  rw [hc.2.2,topThree_unpack]
  cases j using Fin.addCases with
  | left i =>
    have hz : m[i.val]! >>> e = 0 := eq_of_beq
      (List.all_eq_true.mp hs i.val (List.mem_range.mpr i.isLt))
    rw [topThree_low, map_zero, Fin.val_castAdd, hz, unpack_zero]
  | right i =>
    rw [topThree_high, bitMap_unit, topCut,entry_map_range _ i]
    rfl

theorem topCut_encodes {b : BasisChange 3} (hc : Encodes g m)
    (hs : ∀ v, topThree e (g v) = b (topThree e v)) : Encodes b (topCut e m) := by
  refine ⟨by simp [topCut],map_range_lt ?_,fun i => ?_⟩
  · intro i
    have hu := entry_lt hc.1 hc.2.1 (Fin.natAdd e i)
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr
    rw [← pow_add,Nat.add_comm 3 e]
    exact hu
  · rw [← topThree_high e i,← hs,hc.2.2,topThree_unpack,topCut,entry_map_range _ i]
    rfl

end Gruppen2048.Binary.Space
