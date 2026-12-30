module

public import Gruppen2048.LayerSwitchTotal
public import Gruppen2048.LayerRootRowSwitchProduct

/-! Ungemittelte Summe der vollen affinen Systeme. Bei leerem
Variablenpräfix gibt es keine von null verschiedene Zusatzzeile. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch.Bundle

open Root3431.Fold.Project

abbrev Batch := ℕ × List Work

def keep (w : Work) := w.system.extra != some 0

def project (c : Batch) : ClassData :=
  ⟨c.1,(c.2.filter keep).map Work.system⟩

def check (xs : List Batch) := xs.all fun c => c.2.all Work.ok

noncomputable def points (w : Work) :=
  2 ^ w.system.scale * Nat.card {y // accepts w.lower w.top w.system y}

noncomputable def value (xs : List Batch) :=
  (xs.map fun c => c.1 * (c.2.map points).sum).sum

theorem zero {w : Work} (h : ¬ keep w = true) : w.system.solutions = 0 := by
  have he : w.system.extra = some 0 := by simpa [keep] using h
  have hz : IsEmpty {x : Vec w.system.cols.length // w.system.eqn x ∧ ¬ w.system.excluded x} :=
    ⟨fun x => x.property.2 (by simp [System.excluded,he,initial])⟩
  simp [System.solutions]

theorem class_eq {ws : List Work} (h : ws.all Work.ok = true) :
    (((ws.filter keep).map Work.system).map System.solutions).sum =
      (ws.map points).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp h
    have hc : w.system.solutions = points w := Work.amount hw
    by_cases hk : keep w = true
    · simp only [List.filter_cons_of_pos hk,List.map_cons,List.sum_cons,ih ht,hc]
    · simp only [List.filter_cons_of_neg hk,List.map_cons,List.sum_cons,ih ht,← hc,zero hk,zero_add]

theorem amount {m : MarkData} {xs : List Batch} (h : check xs = true)
    (he : m.classes = xs.map project) : m.points = value xs := by
  unfold MarkData.points value
  rw [he,List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact congrArg (c.1 * ·) (class_eq (List.all_eq_true.mp h c hc))

#print axioms zero
#print axioms class_eq
#print axioms amount
end Gruppen2048.Binary.Fourth.Layer.Switch.Bundle
