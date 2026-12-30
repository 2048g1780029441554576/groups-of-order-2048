module

public import Gruppen2048.LayerOrbSeven
public import Gruppen2048.LayerOrbFirst
public import Gruppen2048.LayerOrbBounds

/-! Die vierzehn U-Ebenen über den zwei Familien mit gemeinsamem
Faktor. Spalten von P, Q und Z gemäß LayerOrbWitness.py links. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing Third.Wide Orb

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem orbBound (i : Fin 12) : Module.finrank F (allowed (table i).1) ≤ 2 := by
  fin_cases i
  · exact orbBound0
  · exact orbBound1
  · exact orbBound2
  · exact orbBound3
  · exact orbBound4
  · exact orbBound5
  · exact orbBound6
  · exact orbBound7
  · exact orbBound8
  · exact orbBound9
  · exact orbBound10
  · exact orbBound11

theorem orbDimension (i : Fin 12) : Module.finrank F (allowed (table i).1) = 2 :=
  le_antisymm (orbBound i) (enough (table i).2)

theorem orbAbove (i : Fin 12) : Orb.Above table (table i).1 :=
  Orb.Above.of_dim i (orbBound i)

private theorem reach {A : Datum 5 2 2} (j : Fin 12)
    (hg : ∃ g, A.Admits (table j).1 g) : Orb.Above table A := by
  obtain ⟨_,hp⟩ := hg
  exact (orbAbove j).transport hp

private theorem dim (i : Fin 12) :
    Module.finrank F (solveSpace (table i).1.s) = (orbMiddle i).1 :=
  congrArg Prod.fst (orbMiddle_eq i)

theorem orbOver6 : Orb.Over table F6.s := by
  apply Orb.Over.seven shared6 (dim 6)
  intro i
  fin_cases i
  · exact reach 8 orbPilotMove
  · apply reach 9
    exact checked _ _ (q := fun x => Sparse.ev F6.rows x x) (r := fun x => Sparse.ev F9.rows x x)
      (fun x => F6.cr x x) (fun x => F9.cr x x)
      (ps := [1,2,4,8,16]) (qs := [1,2]) (zs := [2,1]) (by decide +kernel)
  · apply reach 8
    exact checked _ _ (q := fun x => Sparse.ev F6.rows x x) (r := fun x => Sparse.ev F8.rows x x)
      (fun x => F6.cr x x) (fun x => F8.cr x x)
      (ps := [1,2,4,8,16]) (qs := [1,2]) (zs := [1,3]) (by decide +kernel)
  · apply reach 7
    exact checked _ _ (q := fun x => Sparse.ev F6.rows x x) (r := fun x => Sparse.ev F7.rows x x)
      (fun x => F6.cr x x) (fun x => F7.cr x x)
      (ps := [1,2,4,8,16]) (qs := [1,2]) (zs := [2,1]) (by decide +kernel)
  · apply reach 6
    exact checked _ _ (q := fun x => Sparse.ev F6.rows x x) (r := fun x => Sparse.ev F6.rows x x)
      (fun x => F6.cr x x) (fun x => F6.cr x x)
      (ps := [1,2,4,8,16]) (qs := [1,2]) (zs := [3,1]) (by decide +kernel)
  · apply reach 7
    exact checked _ _ (q := fun x => Sparse.ev F6.rows x x) (r := fun x => Sparse.ev F7.rows x x)
      (fun x => F6.cr x x) (fun x => F7.cr x x)
      (ps := [3,2,4,8,16]) (qs := [3,2]) (zs := [3,1]) (by decide +kernel)
  · exact Orb.Above.empty (lt_of_le_of_lt orbMissing6 (by decide +kernel))

theorem orbOver10 : Orb.Over table F10.s := by
  apply Orb.Over.seven shared10 (dim 10)
  intro i
  fin_cases i
  · apply reach 11
    exact checked _ _ (q := fun x => Sparse.ev F10.rows x x) (r := fun x => Sparse.ev F11.rows x x)
      (fun x => F10.cr x x) (fun x => F11.cr x x)
      (ps := [1,6,2,8,16]) (qs := [3,1]) (zs := [1,3]) (by decide +kernel)
  · apply reach 11
    exact checked _ _ (q := fun x => Sparse.ev F10.rows x x) (r := fun x => Sparse.ev F11.rows x x)
      (fun x => F10.cr x x) (fun x => F11.cr x x)
      (ps := [1,2,6,8,16]) (qs := [1,3]) (zs := [1,3]) (by decide +kernel)
  · apply reach 11
    exact checked _ _ (q := fun x => Sparse.ev F10.rows x x) (r := fun x => Sparse.ev F11.rows x x)
      (fun x => F10.cr x x) (fun x => F11.cr x x)
      (ps := [1,2,4,8,16]) (qs := [1,2]) (zs := [1,2]) (by decide +kernel)
  · apply reach 10
    exact checked _ _ (q := fun x => Sparse.ev F10.rows x x) (r := fun x => Sparse.ev F10.rows x x)
      (fun x => F10.cr x x) (fun x => F10.cr x x)
      (ps := [1,4,6,8,16]) (qs := [2,3]) (zs := [1,3]) (by decide +kernel)
  · apply reach 10
    exact checked _ _ (q := fun x => Sparse.ev F10.rows x x) (r := fun x => Sparse.ev F10.rows x x)
      (fun x => F10.cr x x) (fun x => F10.cr x x)
      (ps := [1,4,2,8,16]) (qs := [2,1]) (zs := [1,2]) (by decide +kernel)
  · apply reach 10
    exact checked _ _ (q := fun x => Sparse.ev F10.rows x x) (r := fun x => Sparse.ev F10.rows x x)
      (fun x => F10.cr x x) (fun x => F10.cr x x)
      (ps := [1,2,4,8,16]) (qs := [1,2]) (zs := [2,1]) (by decide +kernel)
  · exact Orb.Above.empty (lt_of_le_of_lt orbMissing10 (by decide +kernel))

def orbParents : Fin 8 → Fin 12 := ![0,1,2,3,4,5,6,10]

theorem orbOver (i : Fin 8) : Orb.Over table (table (orbParents i)).1.s := by
  fin_cases i
  · exact Orb.Over.full (orbAbove 0) (dim 0)
  · exact Orb.Over.full (orbAbove 1) (dim 1)
  · exact Orb.Over.full (orbAbove 2) (dim 2)
  · exact Orb.Over.full (orbAbove 3) (dim 3)
  · exact Orb.Over.full (orbAbove 4) (dim 4)
  · exact Orb.Over.full (orbAbove 5) (dim 5)
  · exact orbOver6
  · exact orbOver10

#print axioms orbOver
#print axioms orbDimension

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
