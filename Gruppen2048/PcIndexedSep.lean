module

public import Gruppen2048.PcIndexedTrap

/-!
# Trennung von Bahnen mit expliziten Zeugen

Für jede Bahn wird eine eigene Wegetabelle mitgeführt. Sie nennt zu jeder
Maskenmenge und jedem Erzeuger das Ziel innerhalb der Bahn, so dass die
Abgeschlossenheit ohne Suche geprüft wird. Die Prüfung ist korrekt
bezüglich `separates`.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Wie `separates`, jedoch mit einer Wegetabelle je Bahn.
Listen verschiedener Länge werden abgelehnt und nicht abgeschnitten. -/
def separatesAt (vs : List ℕ) (as : LineTable) :
    List (List Lines) → List (List ℕ) → List (List (List Dest)) → Bool
  | [], [], [] => true
  | ts :: tss, bs :: bss, rs :: routes =>
    trappedAt vs as ts bs rs && bss.all (avoids ts) && separatesAt vs as tss bss routes
  | _, _, _ => false

/-- Eine einzelne Bahn mit Wegetabelle wird vor eine bereits geprüfte
Trennung gesetzt. Damit lassen sich große Tabellen bahnweise prüfen. -/
theorem separates_cons_at {vs : List ℕ} {as : LineTable} {ts : List Lines} {bs : List ℕ}
    {rs : List (List Dest)} {tss : List (List Lines)} {bss : List (List ℕ)}
    (h : trappedAt vs as ts bs rs = true) (ha : bss.all (avoids ts) = true)
    (h' : separates vs as tss bss = true) :
    separates vs as (ts :: tss) (bs :: bss) = true := by
  simp only [separates, Bool.and_eq_true]
  exact ⟨⟨trappedAt_sound h, ha⟩, h'⟩

/-- Die Prüfung mit Wegetabellen impliziert die ursprüngliche Trennung. -/
theorem separatesAt_sound {vs : List ℕ} {as : LineTable} {tss : List (List Lines)}
    {bss : List (List ℕ)} {routes : List (List (List Dest))}
    (h : separatesAt vs as tss bss routes = true) :
    separates vs as tss bss = true := by
  induction tss generalizing bss routes with
  | nil =>
    cases bss with
    | nil => rfl
    | cons bs bss =>
      -- Überzählige Basen werden abgelehnt.
      cases routes <;> simp [separatesAt] at h
  | cons ts tss ih =>
    cases bss with
    | nil =>
      -- Überzählige Bahnen werden abgelehnt.
      cases routes <;> simp [separatesAt] at h
    | cons bs bss =>
      cases routes with
      | nil =>
        -- Fehlende Wegetabellen werden abgelehnt.
        simp [separatesAt] at h
      | cons rs routes =>
        simp only [separatesAt, Bool.and_eq_true] at h
        exact separates_cons_at h.1.1 h.1.2 (ih h.2)

end Gruppen2048.PC.Mark
