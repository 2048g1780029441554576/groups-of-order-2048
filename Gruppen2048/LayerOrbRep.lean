module

public import Gruppen2048.LayerOrbGateA
public import Gruppen2048.LayerOrbGateB
public import Gruppen2048.LayerOrbGateC

/-! Gemeinsame C-Zeilen für die Gruppierung und die Fixpunktrechnung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

set_option maxRecDepth 8192

theorem orbHas (i : I) (j : Jobs i) : HasC (a i) (orbData i j) := by
  have hh (t : Fin 12) : ∀ x ∈ orbCs t, HasC (table t) x := by
    fin_cases t
    · exact orbHas0
    · exact orbHas1
    · exact orbHas2
    · exact orbHas3
    · exact orbHas4
    · exact orbHas5
    · exact orbHas6
    · exact orbHas7
    · exact orbHas8
    · exact orbHas9
    · exact orbHas10
    · exact orbHas11
  apply hh ⟨i.val,i.isLt⟩
  have hj : j.val < (orbCs ⟨i.val,i.isLt⟩).length := by rw [orbLengths i]; exact j.isLt
  rw [orbData,getElem!_pos (orbCs ⟨i.val,i.isLt⟩) j.val hj]
  exact List.getElem_mem hj

noncomputable def orbRep (i : I) (j : Jobs i) : stab (a i) :=
  ⟨Third.Support.pick 5 (orbCols i j),(orbHas i j).stabilizes⟩

theorem orbRep_enc (i : I) (j : Jobs i) : Encodes (orbRep i j).val (orbCols i j) := by
  obtain ⟨P,Q,Z,U,hP,_⟩ := orbHas i j
  change Encodes (Third.Support.pick 5 (orbData i j).1) _
  rw [Third.Support.pick_eq hP]
  exact hP

theorem orbRep_unit (i : I) (j : Jobs i) (t : Fin 5) :
    (orbRep i j).val (unit t) = unpack 5 (orbCols i j)[t.val]! :=
  (orbRep_enc i j).2.2 t

theorem orbRep_changes (i : I) (j : Jobs i) :
    ∃ Q Z U : First 2,
      Q.toLinearMap = bitMap 2 (orbQs i j) ∧ Z.toLinearMap = bitMap 2 (orbZs i j) ∧
      U.toLinearMap = bitMap 2 (orbUs i j) ∧
      (a i).1.Admits (a i).1 ((orbRep i j).val,Q,Z) ∧
      (∀ z, U ((a i).2.T z) = (a i).2.T (Z z)) ∧
      ∀ v z, U ((a i).2.C v z) = (a i).2.C ((orbRep i j).val v) (Z z) := by
  obtain ⟨P,Q,Z,U,hP,h⟩ := orbHas i j
  have he : (orbRep i j).val = P := Third.Support.pick_eq hP
  rw [he]
  exact ⟨Q,Z,U,h⟩

theorem orbRep_zero : orbRep ⟨0,by decide +kernel⟩ ⟨0,by decide +kernel⟩ = 1 :=
  Subtype.ext (Third.Support.pick_eq (Third.Support.units_ok 5))

#print axioms orbRep_unit
#print axioms orbRep_changes
#print axioms orbRep_zero

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
