module

public import Gruppen2048.Pc42212Finish

/-! Wegprüfung mit beliebigen Zugriffsfunktionen. Matrizen und Weg werden über
Funktionen `f` und `r` gelesen, etwa über ausgeglichene Suchbäume. Stimmen diese
unterhalb von `n` mit den flachen Listen überein, so folgt aus der Prüfung
`readRoute` die gewöhnliche Prüfung `routeCheck`. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Prüft einen einzelnen Wegeintrag; Matrizen und Weg werden über die
Zugriffsfunktionen `f` und `r` gelesen. -/
def readRoute (f : ℕ → List ℕ) (gens : List (List ℕ)) (r : ℕ → ℕ × ℕ) (i : ℕ) : Bool :=
  i == 0 || (decide ((r i).1 < i) && decide ((r i).2 < gens.length) &&
    (f i == (gens[(r i).2]!).map (applyBits (f (r i).1))))

/-- Zugriff auf eine über `List.range` tabellierte Funktion. -/
private theorem get_map_range {α : Type} [Inhabited α] {n i : ℕ} (g : ℕ → α) (hi : i < n) :
    ((List.range n).map g)[i]! = g i := by
  simp [hi]

/-- Ist `l` die Tabelle von `g`, so liest `g` unterhalb von `n` die Einträge von `l`. -/
theorem read_of_map {α : Type} [Inhabited α] {n : ℕ} {g : ℕ → α} {l : List α}
    (h : (List.range n).map g = l) : ∀ i < n, g i = l[i]! := by
  intro i hi
  subst h
  exact (get_map_range g hi).symm

/-- Fassung von `routeCheck_of_index` für beliebige Zugriffsfunktionen auf
Matrizen und Weg. -/
theorem routeCheck_of_read {n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    {f : ℕ → List ℕ} {r : ℕ → ℕ × ℕ}
    (hm : ∀ i < n, f i = ms[i]!) (hr : ∀ i < n, r i = route[i]!)
    (hc : (List.range n).all (readRoute f gens r) = true) :
    routeCheck n ms gens route = true := by
  unfold routeCheck
  refine List.all_eq_true.mpr fun i hi => ?_
  have hin : i < n := List.mem_range.mp hi
  have h : readRoute f gens r i = true := List.all_eq_true.mp hc i hi
  unfold readRoute at h
  -- Zugriffe am Index `i` durch Zugriffe auf die flachen Listen ersetzen.
  rw [hr i hin, hm i hin] at h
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
    rw [hm _ hj] at h3
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨h1, h2⟩, h3⟩

/-- Eine vollständige Prüfung über Zugriffsfunktionen liefert `routeCheck` für
den tabellierten Weg. -/
theorem Confirm.readRoute_ok {n : ℕ} {ms gens : List (List ℕ)} {f : ℕ → List ℕ}
    {r : ℕ → ℕ × ℕ}
    (hm : ∀ i < n, f i = ms[i]!) (h : Confirm (readRoute f gens r) 0 n) :
    routeCheck n ms gens ((List.range n).map r) = true :=
  routeCheck_of_read hm (fun _ hi => (get_map_range r hi).symm) h.all

/-- Wie `Confirm.readRoute_ok`, jedoch für einen vorgegebenen flachen Weg. -/
theorem Confirm.readRoute_ok_of_read {n : ℕ} {ms gens : List (List ℕ)}
    {route : List (ℕ × ℕ)} {f : ℕ → List ℕ} {r : ℕ → ℕ × ℕ}
    (hm : ∀ i < n, f i = ms[i]!) (hr : ∀ i < n, r i = route[i]!)
    (h : Confirm (readRoute f gens r) 0 n) :
    routeCheck n ms gens route = true :=
  routeCheck_of_read hm hr h.all

/-- Wie `Confirm.readRoute_ok`, wobei die Matrizenliste als Tabelle der
Zugriffsfunktion gegeben ist. -/
theorem Confirm.readRoute_ok_of_map {n : ℕ} {ms gens : List (List ℕ)} {f : ℕ → List ℕ}
    {r : ℕ → ℕ × ℕ}
    (hm : (List.range n).map f = ms) (h : Confirm (readRoute f gens r) 0 n) :
    routeCheck n ms gens ((List.range n).map r) = true :=
  Confirm.readRoute_ok (read_of_map hm) h

/-- Die blockweise Prüfung `routeEntry` ist der Sonderfall mit Blockzugriff. -/
theorem routeEntry_eq_readRoute (mb : List (List (List ℕ))) (gens : List (List ℕ))
    (routes : List (List (ℕ × ℕ))) :
    routeEntry mb gens routes = readRoute (atBlock mb) gens (atBlock routes) := by
  funext i
  rfl

end Gruppen2048.PC.Plane
