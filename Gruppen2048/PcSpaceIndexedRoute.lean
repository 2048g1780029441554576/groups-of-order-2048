module

public import Gruppen2048.PcSpaceIndex

/-! Wegprüfung mit Blockzugriff. Die schnelle Prüfung `quickRoute` liest Matrizen und
Weg über `atBlock`; stellen die Blocklisten die flachen Listen dar, so folgt daraus
die gewöhnliche Prüfung `routeCheck`. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Prüft einen Erreichbarkeitsweg wie `routeCheck`, greift auf Matrizen und
Wegeinträge jedoch blockweise zu. -/
def quickRoute (n : ℕ) (ms : List (List (List ℕ))) (gens : List (List ℕ))
    (route : List (List (ℕ × ℕ))) : Bool :=
  (List.range n).all fun i =>
    i == 0 ||
      (decide ((atBlock route i).1 < i) && decide ((atBlock route i).2 < gens.length) &&
        (atBlock ms i ==
          (gens[(atBlock route i).2]!).map (applyBits (atBlock ms (atBlock route i).1))))

/-- Eine erfolgreiche blockweise Prüfung liefert die Prüfung der dargestellten
flachen Listen. -/
theorem routeCheck_of_index {n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    {M : List (List (List ℕ))} {R : List (List (ℕ × ℕ))}
    (hm : represents n M ms) (hr : represents n R route)
    (hc : quickRoute n M gens R = true) : routeCheck n ms gens route = true := by
  unfold quickRoute at hc
  unfold routeCheck
  refine List.all_eq_true.mpr fun i hi => ?_
  have hin : i < n := List.mem_range.mp hi
  have h : (i == 0 ||
      (decide ((atBlock R i).1 < i) && decide ((atBlock R i).2 < gens.length) &&
        (atBlock M i ==
          (gens[(atBlock R i).2]!).map
            (applyBits (atBlock M (atBlock R i).1))))) = true :=
    List.all_eq_true.mp hc i hi
  -- Zugriffe am Index `i` durch Zugriffe auf die flachen Listen ersetzen.
  rw [represents.get hr hin, represents.get hm hin] at h
  change (i == 0 ||
      (decide ((route[i]!).1 < i) && decide ((route[i]!).2 < gens.length) &&
        (ms[i]! == (gens[(route[i]!).2]!).map
          (applyBits (ms[(route[i]!).1]!))))) = true
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · right
    rw [Bool.and_eq_true] at h
    obtain ⟨h12, h3⟩ := h
    rw [Bool.and_eq_true] at h12
    obtain ⟨h1, h2⟩ := h12
    -- Der Vorgängerindex liegt unter `i` und damit ebenfalls unter `n`.
    have hj : (route[i]!).1 < n := Nat.lt_trans (of_decide_eq_true h1) hin
    rw [represents.get hm hj] at h3
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨h1, h2⟩, h3⟩

end Gruppen2048.PC.Plane
