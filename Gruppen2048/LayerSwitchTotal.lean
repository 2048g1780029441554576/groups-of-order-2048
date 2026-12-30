module

public import Gruppen2048.LayerSwitchPrefix

/-! Die gewichteten Beiträge zu einer Marke haben denselben Nenner.
Jede Teilung wird durch eine Gleichung über Kardinalitäten abgesichert. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

structure ClassData where
  weight : ℕ
  parts : List System

structure MarkData where
  order : ℕ
  shiftBits : ℕ
  classes : List ClassData

namespace MarkData

def divisor (a : MarkData) := a.order * 2^a.shiftBits

def ok (a : MarkData) : Bool :=
  decide (0 < a.order) && ((a.classes.map ClassData.weight).sum == a.order) &&
    a.classes.all (fun c => c.parts.all System.valid)

def cost (a : MarkData) :=
  (a.classes.map fun c => c.weight * (c.parts.map System.compute).sum).sum

noncomputable def points (a : MarkData) :=
  (a.classes.map fun c => c.weight * (c.parts.map System.solutions).sum).sum

theorem points_eq {a : MarkData} (h : a.ok = true) : a.points = a.cost := by
  unfold points cost
  congr 1
  apply List.map_congr_left
  intro c hc
  congr 2
  apply List.map_congr_left
  intro s hs
  exact s.correct (List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp h).2 c hc) s hs)

def test (a : MarkData) (v : ℕ) :=
  a.ok && (a.cost == a.divisor * v)

theorem correct {a : MarkData} {v : ℕ} (h : a.test v = true) :
    0 < a.divisor ∧ (a.classes.map ClassData.weight).sum = a.order ∧
      a.points = a.divisor * v := by
  obtain ⟨hok,he⟩ := Bool.and_eq_true_iff.mp h
  rw [points_eq hok]
  simp only [ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hok
  exact ⟨Nat.mul_pos hok.1.1 (by positivity),hok.1.2,eq_of_beq he⟩
end MarkData

noncomputable def total (ms : List MarkData) :=
  (ms.map (fun a => a.points / a.divisor)).sum

theorem join {a : MarkData} {as : List MarkData} {s t : ℕ}
    (h : a.test s = true) (ht : total as = t) :
    total (a::as) = s+t := by
  obtain ⟨hp,_,eq⟩ := MarkData.correct h
  change a.points / a.divisor + total as = _
  rw [ht,eq,Nat.mul_div_cancel_left _ hp]

#print axioms MarkData.correct
#print axioms join
end Gruppen2048.Binary.Fourth.Layer.Switch
