module

public import Gruppen2048.LayerOrbActions
public import Gruppen2048.LayerOrbRep
public import Gruppen2048.LayerOrbRealized

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Orb

abbrev OrbFormula (i : I) := Formula (orbRep i) (fun j => ((block i).entries.get j).weight)

theorem orbFormula0 : OrbFormula (⟨0,by decide⟩ : I) :=
  formula_of_lines (r := 2) (n := 3) (H := stab (a (⟨0,by decide⟩ : I)))
    (orbRep (⟨0,by decide⟩ : I)) (fun j => ((block (⟨0,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨0,by decide⟩ : I)) (fun _ => rfl) orbFront0 orbTop0_ok orbBot3_ok
    orbGrid0 orbValid0 orbLines0

theorem orbFormula1 : OrbFormula (⟨1,by decide⟩ : I) :=
  formula_of_lines (r := 2) (n := 3) (H := stab (a (⟨1,by decide⟩ : I)))
    (orbRep (⟨1,by decide⟩ : I)) (fun j => ((block (⟨1,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨1,by decide⟩ : I)) (fun _ => rfl) orbFront1 orbTop1_ok orbBot3_ok
    orbGrid1 orbValid1 orbLines1

theorem orbFormula2 : OrbFormula (⟨2,by decide⟩ : I) :=
  formula_of_lines (r := 3) (n := 2) (H := stab (a (⟨2,by decide⟩ : I)))
    (orbRep (⟨2,by decide⟩ : I)) (fun j => ((block (⟨2,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨2,by decide⟩ : I)) (fun _ => rfl) orbFront2 orbTop2_ok orbBot2_ok
    orbGrid2 orbValid2 orbLines2

theorem orbFormula3 : OrbFormula (⟨3,by decide⟩ : I) :=
  formula_of_lines (r := 3) (n := 2) (H := stab (a (⟨3,by decide⟩ : I)))
    (orbRep (⟨3,by decide⟩ : I)) (fun j => ((block (⟨3,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨3,by decide⟩ : I)) (fun _ => rfl) orbFront3 orbTop3_ok orbBot2_ok
    orbGrid3 orbValid3 orbLines3

theorem orbFormula4 : OrbFormula (⟨4,by decide⟩ : I) :=
  formula_of_lines (r := 3) (n := 2) (H := stab (a (⟨4,by decide⟩ : I)))
    (orbRep (⟨4,by decide⟩ : I)) (fun j => ((block (⟨4,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨4,by decide⟩ : I)) (fun _ => rfl) orbFront4 orbTop4_ok orbBot2_ok
    orbGrid4 orbValid4 orbLines4

theorem orbFormula5 : OrbFormula (⟨5,by decide⟩ : I) :=
  formula_of_lines (r := 4) (n := 1) (H := stab (a (⟨5,by decide⟩ : I)))
    (orbRep (⟨5,by decide⟩ : I)) (fun j => ((block (⟨5,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨5,by decide⟩ : I)) (fun _ => rfl) orbFront5 orbTop5_ok orbBot1_ok
    orbGrid5 orbValid5 orbLines5

theorem orbFormula6 : OrbFormula (⟨6,by decide⟩ : I) :=
  formula_of_lines (r := 2) (n := 3) (H := stab (a (⟨6,by decide⟩ : I)))
    (orbRep (⟨6,by decide⟩ : I)) (fun j => ((block (⟨6,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨6,by decide⟩ : I)) (fun _ => rfl) orbFront6 orbTop1_ok orbBot3_ok
    orbGrid1 orbValid1 orbLines6

theorem orbFormula7 : OrbFormula (⟨7,by decide⟩ : I) :=
  formula_of_lines (r := 2) (n := 3) (H := stab (a (⟨7,by decide⟩ : I)))
    (orbRep (⟨7,by decide⟩ : I)) (fun j => ((block (⟨7,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨7,by decide⟩ : I)) (fun _ => rfl) orbFront7 orbTop7_ok orbBot3_ok
    orbGrid7 orbValid7 orbLines7

theorem orbFormula8 : OrbFormula (⟨8,by decide⟩ : I) :=
  formula_of_lines (r := 2) (n := 3) (H := stab (a (⟨8,by decide⟩ : I)))
    (orbRep (⟨8,by decide⟩ : I)) (fun j => ((block (⟨8,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨8,by decide⟩ : I)) (fun _ => rfl) orbFront8 orbTop7_ok orbBot3_ok
    orbGrid7 orbValid7 orbLines8

theorem orbFormula9 : OrbFormula (⟨9,by decide⟩ : I) :=
  formula_of_lines (r := 2) (n := 3) (H := stab (a (⟨9,by decide⟩ : I)))
    (orbRep (⟨9,by decide⟩ : I)) (fun j => ((block (⟨9,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨9,by decide⟩ : I)) (fun _ => rfl) orbFront9 orbTop1_ok orbBot3_ok
    orbGrid1 orbValid1 orbLines9

theorem orbFormula10 : OrbFormula (⟨10,by decide⟩ : I) :=
  formula_of_lines (r := 3) (n := 2) (H := stab (a (⟨10,by decide⟩ : I)))
    (orbRep (⟨10,by decide⟩ : I)) (fun j => ((block (⟨10,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨10,by decide⟩ : I)) (fun _ => rfl) orbFront10 orbTop10_ok orbBot2_ok
    orbGrid10 orbValid10 orbLines10

theorem orbFormula11 : OrbFormula (⟨11,by decide⟩ : I) :=
  formula_of_lines (r := 3) (n := 2) (H := stab (a (⟨11,by decide⟩ : I)))
    (orbRep (⟨11,by decide⟩ : I)) (fun j => ((block (⟨11,by decide⟩ : I)).entries.get j).weight)
    (orbCols (⟨11,by decide⟩ : I)) (fun _ => rfl) orbFront11 orbTop3_ok orbBot2_ok
    orbGrid3 orbValid3 orbLines11

theorem orbFormula (i : I) : OrbFormula i := by
  have hh : ∀ t : Fin 12, OrbFormula ⟨t.val,t.isLt⟩ := by
    intro t
    fin_cases t
    · exact orbFormula0
    · exact orbFormula1
    · exact orbFormula2
    · exact orbFormula3
    · exact orbFormula4
    · exact orbFormula5
    · exact orbFormula6
    · exact orbFormula7
    · exact orbFormula8
    · exact orbFormula9
    · exact orbFormula10
    · exact orbFormula11
  exact hh ⟨i.val,i.isLt⟩

/-- Alle 359 Vertreter stehen in der Reihenfolge der C-Zeilen. -/
noncomputable def g : Groups a := fun i =>
  grouping (a := a i) (u := block i) (orbRep i) (orbFormula i)

theorem orbRep_eq (i : I) (j : Jobs i) : (g i).rep j = orbRep i j := rfl

theorem orbWithGroups (codes : ∀ i j, Row a o g i j) :
    profileCount [5,2,2,2] = 171709 := orbWithStarts g codes

#print axioms orbFormula
#print axioms g
#print axioms orbRep_eq
#print axioms orbWithGroups

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
