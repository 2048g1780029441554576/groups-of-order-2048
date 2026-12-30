module

public import Gruppen2048.PcSpacePlaneCount

/-! Blockweise Berechnung der Summen für eine Schicht vom Rang vier. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {e : ℕ} {u v : List (List ℕ)} {s : Axis} {n a b c f n' a' b' c' f' : ℕ}

def outerSums (e : ℕ) (ms : List (List ℕ)) (a b c f : ℕ) : Prop :=
  (ms.map (valueAt (e+2) 4)).sum = a ∧
  (ms.map (valueAt (e+2) 3)).sum = b ∧
  ((ms.map (cutPlane e)).map (valueAt e 2)).sum = c ∧
  ((ms.map (cutPlane e)).map (valueAt e 1)).sum = f

instance : Decidable (outerSums e u a b c f) := by
  unfold outerSums
  infer_instance

theorem outerSums.append (hu : outerSums e u a b c f) (hv : outerSums e v a' b' c' f') :
    outerSums e (u ++ v) (a+a') (b+b') (c+c') (f+f') := by
  simp only [outerSums, List.map_append, List.sum_append, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, and_self]

def partialMass (k n a b c f : ℕ) :=
  (a / (n * frames k k) - b / (n * frames (k-1) (k-1))) -
    (c / (n * frames 2 2) - f / (n * frames 1 1))

theorem outerSums.eval (hu : outerSums e u a b c f) (hl : u.length = n) :
    listRanks (e+2) 4 u - listRanks e 2 (u.map (cutPlane e)) =
      partialMass 4 n a b c f := by
  unfold listRanks listOrbits partialMass
  simp only [show 4-1 = 3 from rfl, show 2-1 = 1 from rfl,
    List.length_map, hl, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

def lineSums (e : ℕ) (ms : List (List ℕ)) (s : Axis) (n a b c f : ℕ) : Prop :=
  let fixed := ms.filter (fixesAxis s)
  fixed.length = n ∧
  ((fixed.map (s.cut e)).map (valueAt (e+1) 3)).sum = a ∧
  ((fixed.map (s.cut e)).map (valueAt (e+1) 2)).sum = b ∧
  ((fixed.map (cutPlane e)).map (valueAt e 2)).sum = c ∧
  ((fixed.map (cutPlane e)).map (valueAt e 1)).sum = f

instance : Decidable (lineSums e u s n a b c f) := by
  unfold lineSums
  infer_instance

theorem lineSums.append (hu : lineSums e u s n a b c f) (hv : lineSums e v s n' a' b' c' f') :
    lineSums e (u ++ v) s (n+n') (a+a') (b+b') (c+c') (f+f') := by
  simp only [lineSums, List.filter_append, List.length_append, List.map_append, List.sum_append,
    hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1,
    hv.2.2.2.2, and_self]

theorem lineSums.eval (hu : lineSums e u s n a b c f) :
    axisContribution e u s = partialMass 3 n a b c f := by
  unfold axisContribution listRanks listOrbits partialMass
  simp only [show 3-1 = 2 from rfl, show 2-1 = 1 from rfl, List.length_map, hu.1, hu.2.1,
    hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2]

end Gruppen2048.Binary.Space
