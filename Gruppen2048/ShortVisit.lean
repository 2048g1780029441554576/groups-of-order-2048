module

public import Gruppen2048.ShortRules

/-! Die Kontrolle der Geraden ist eine Aussage über jede Summe von
Spaltenpaaren. Die Reihenfolge spielt keine Rolle. Wir durchlaufen die
beiden Fälle einer Spalte direkt, ohne die Liste der Paarsummen anzulegen. -/
@[expose] public section

namespace Gruppen2048.PC.Mark.Slope
open Gruppen2048.Binary

set_option Elab.async false
set_option maxHeartbeats 4100000

def Plan.visit (u : Plan) (j : ℕ) : List LinePair → ℕ → ℕ → Bool
  | [], x, y => u.test j (x,y)
  | q :: qs, x, y =>
    u.visit j qs x y && u.visit j qs (x ^^^ q.1) (y ^^^ q.2)

variable {u : Plan} {j x y : ℕ} {qs : List LinePair}

theorem Plan.visit_test (h : u.visit j qs x y = true) :
    u.test j (x,y) = true ∧
    ∀ p ∈ pairSums qs, u.test j (x ^^^ p.1, y ^^^ p.2) = true := by
  induction qs generalizing x y with
  | nil => exact ⟨h,by simp [pairSums]⟩
  | cons q qs ih =>
    rw [visit,Bool.and_eq_true] at h
    obtain ⟨h0,h1⟩ := ih h.1
    obtain ⟨h2,h3⟩ := ih h.2
    refine ⟨h0,?_⟩
    intro p hp
    simp only [pairSums,List.mem_append,List.mem_cons,List.mem_map] at hp
    rcases hp with hp|rfl|⟨v,hv,rfl⟩
    · exact h1 p hp
    · exact h2
    · simpa only [Nat.xor_assoc] using h3 v hv

def Plan.visited (u : Plan) (j : ℕ) (ps : List LinePair) (ds : List ℕ) : Bool :=
  ps.map Prod.fst == u.axes && ps.map Prod.snd == ds.map (applyBits u.axes) &&
    u.visit j ps 0 0

theorem Plan.visited_sound {ds : List ℕ} (h : u.visited j qs ds = true) :
    u.checked j qs ds = true := by
  rw [visited,Bool.and_eq_true] at h
  rw [checked,Bool.and_eq_true]
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  intro p hp
  simpa only [Nat.zero_xor,Prod.mk.eta] using (visit_test h.2).2 p hp

end Gruppen2048.PC.Mark.Slope

#print axioms Gruppen2048.PC.Mark.Slope.Plan.visited_sound
