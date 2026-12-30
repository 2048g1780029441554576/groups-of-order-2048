module

public import Gruppen2048.PcSpaceAxisSection
public import Gruppen2048.PcSpaceAxisBits
public import Gruppen2048.PcSpacePlaneKernel
public import Gruppen2048.PcSpaceRightTable

/-! Die Spalten der induzierten Wirkungen entlang einer Geraden und
entlang der ganzen Ebene lassen sich aus den ursprünglichen Spalten ablesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e : ℕ} {m : List ℕ} {g : BasisChange (e+2)}

def cutPlane (e : ℕ) (m : List ℕ) :=
  (List.range e).map (fun i => (m[i+2]!) >>> 2)

def Axis.liftIndex (s : Axis) (e : ℕ) : ℕ → ℕ
  | 0 => (s.pivot e).val
  | i+1 => i+2

def Axis.cut (s : Axis) (e : ℕ) (m : List ℕ) :=
  (List.range (e+1)).map (fun i => s.reduceBits (m[s.liftIndex e i]!))

theorem encodes_cutPlane {b : BasisChange e} (h : Encodes g m)
    (hs : ∀ v, dropTwo e (g v) = b (dropTwo e v)) : Encodes b (cutPlane e m) := by
  refine ⟨by simp [cutPlane],map_range_lt ?_,fun i => ?_⟩
  · intro i
    have hu := entry_lt h.1 h.2.1 i.succ.succ
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 2)).mpr (by rwa [← pow_add])
  · rw [← dropTwo_unit i,← hs,h.2.2,dropTwo_unpack,cutPlane,entry_map_range _ i]
    rfl

theorem Axis.liftIndex_lt (s : Axis) (i : Fin (e+1)) :
    s.liftIndex e i.val < e+2 := by
  cases i using Fin.cases with
  | zero => exact (s.pivot e).isLt
  | succ j => simp [liftIndex]

theorem Axis.encodes_cut (s : Axis) {b : BasisChange (e+1)} (h : Encodes g m)
    (hs : ∀ v, s.project e (g v) = b (s.project e v)) :
    Encodes b (s.cut e m) := by
  refine ⟨by simp [cut],map_range_lt ?_,fun i => ?_⟩
  · intro i
    apply s.reduceBits_lt
    exact entry_lt h.1 h.2.1 ⟨_,s.liftIndex_lt i⟩
  · rw [cut,entry_map_range _ i]
    cases i using Fin.cases with
    | zero =>
      rw [← s.project_pivot e,← hs,h.2.2,s.project_unpack]
      rfl
    | succ j =>
      rw [← s.project_rest j,← hs,h.2.2,s.project_unpack]
      rfl

end Gruppen2048.Binary.Space
