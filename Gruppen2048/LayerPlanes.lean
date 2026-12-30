module

public import Gruppen2048.CubicWideEight
public import Gruppen2048.Substitution5
public import Gruppen2048.Substitution4

/-! Die tatsächlich benötigten Elternräume für die vier Profile mit e = 2.
Die Koordinaten folgen jeweils places4, places5, places6. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Wide Third.Pairing

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def planes5 : List (List ℕ) :=
  [[1,2], [1,32], [1,34], [1,64], [2,4], [2,68], [2,580], [2,1024]]

def planes4 : List (List ℕ) :=
  [[1,2], [1,16], [1,18], [1,32], [2,4], [2,36], [2,164], [2,256]]

theorem cover5 : covers 5 15 places5 planes5 := by unfold covers; decide +kernel
theorem cover4 : covers 4 10 places4 planes4 := by unfold covers; decide +kernel

theorem eight5 {h : ℕ} (A : Datum 5 2 h) (hh : 2 ≤ h) :
    ∃ r ∈ planes5, ∃ P : First 5, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec places_good5) r) := by
  obtain ⟨r,hr,hP⟩ := covered places_good5 cover5 A hh
  exact ⟨r,(List.mem_filter.mp hr).1,hP⟩

theorem eight6 {h : ℕ} (A : Datum 6 2 h) (hh : 2 ≤ h) :
    ∃ r ∈ planes6, ∃ P : First 6, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec places_good6) r) := by
  obtain ⟨r,hr,hP⟩ := covered places_good6 cover6 A hh
  exact ⟨r,(List.mem_filter.mp hr).1,hP⟩

theorem dimensions5 :
    planes5.map (solveDim 5 (solveTable 5 places5)) = [3,2,2,2,3,2,2,2] := by decide +kernel

theorem two5 (A : Datum 5 2 3) :
    ∃ r ∈ [[1,2],[2,4]], ∃ P : First 5, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec places_good5) r) := by
  have he : eligible 5 3 (solveTable 5 places5) planes5 = [[1,2],[2,4]] := by decide +kernel
  have hc := covered places_good5 cover5 A (by decide)
  rwa [he] at hc

theorem dimensions4 :
    planes4.map (solveDim 4 (solveTable 4 places4)) = [3,2,2,2,3,2,2,2] := by decide +kernel

theorem two4 (A : Datum 4 2 3) :
    ∃ r ∈ [[1,2],[2,4]], ∃ P : First 4, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec places_good4) r) := by
  have he : eligible 4 3 (solveTable 4 places4) planes4 = [[1,2],[2,4]] := by decide +kernel
  have hc := covered places_good4 cover4 A (by decide)
  rwa [he] at hc

#print axioms eight5
#print axioms eight6
#print axioms two4
#print axioms two5

end Gruppen2048.Binary.Fourth.Layer
