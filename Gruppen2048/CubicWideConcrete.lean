module

public import Gruppen2048.CubicWidePrefix

/-! The two concrete three-dimensional solution spaces. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def jA : Idx rows623 := ⟨[1,2],by decide⟩
def jB : Idx rows623 := ⟨[2,4],by decide⟩

noncomputable def sA := family623 jA
noncomputable def sB := family623 jB

theorem rowsA : SolveRows places_good6 sA [1,2] := family_rows _ (good623 _ jA.property)
theorem rowsB : SolveRows places_good6 sB [2,4] := family_rows _ (good623 _ jB.property)

noncomputable def RA : Shared sA := sharedAt places_good6 rowsA 0
  (fun i => ⟨i.val,by omega⟩) (fun i => ⟨i.val,by omega⟩)
  (fun _ _ he => Fin.ext (congrArg (fun z : Fin 6 => z.val) he))
  (by decide +kernel) (by decide +kernel)

noncomputable def RB : Shared sB := sharedAt places_good6 rowsB 0
  (fun i => ⟨i.val+1,by omega⟩) (fun i => ⟨i.val+1,by omega⟩)
  (fun _ _ he => Fin.ext (Nat.succ.inj (congrArg Fin.val he)))
  (by decide +kernel) (by decide +kernel)

theorem coordinates6 {s : Family 6 2} (R : Shared s) (bs : List (List ℕ))
    (h : ∀ (l : Fin 6) (k : Fin 2) (j : Fin 3),
      action R (unit l) (unit k) j = unpack 3 (bs[l.val]!)[k.val]! j) :
    SolutionColumns (model R) [1,2] bs := by
  have hc : ∀ (k : Fin 2) (j : Fin 3), square (unit k) j =
      unpack 3 [1,2][k.val]! j := by decide +kernel
  exact ⟨fun k => funext (hc k), fun l k => funext (h l k)⟩

noncomputable def runA : Suite (r := 2) (n := 4) sA small small ms2 where
  R := RA
  D := blockSmall RA (fun _ => rfl) (fun _ => rfl)
  dim := by rw [solve_finrank_dim places_good6 rowsA,solveTable6_eq]; decide +kernel
  moves := moveSmall (n := 4) RA (fun _ => rfl) (fun _ => rfl)
  inputs := ⟨places_good6,_,_,_,rowsA,coordinates6 RA bs2 (by decide +kernel),motions2⟩

noncomputable def runB : Suite (r := 3) (n := 3) sB upper middle ms3 where
  R := RB
  D := blockUpper RB (fun _ => rfl) (fun _ => rfl)
  dim := by rw [solve_finrank_dim places_good6 rowsB,solveTable6_eq]; decide +kernel
  moves := moveUpper (n := 3) RB (fun _ => rfl) (fun _ => rfl)
  inputs := ⟨places_good6,_,_,_,rowsB,coordinates6 RB bs3 (by decide +kernel),motions3⟩

#print axioms runA
#print axioms runB

end Gruppen2048.Binary.Third.Wide.Three
