module

public import Gruppen2048.PcLineOrbit

/-!
# Indizierte Zeugen für den Transport von Masken

Die Suche in `ts.any (carries a s)` wird durch explizite Indizes ersetzt.
Ein Ziel nennt die Position der Zielmenge in der Tabelle und für jede
ihrer Masken die Position eines passenden Paares der Wirkung. Der Kern
muss dadurch nur noch nachschlagen und vergleichen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Index der Zielmenge und Indizes der Paare für ihre Masken, der Reihe nach. -/
abbrev Dest := ℕ × List ℕ

/-- Das Paar an der Stelle `i` führt von einer Maske aus `s` zur Maske `y`. -/
def carryWitness (a : List (ℕ × ℕ)) (s : List ℕ) (y i : ℕ) : Bool :=
  match a[i]? with
  | some p => p.2 == y && s.contains p.1
  | none => false

/-- Jede Maske hat genau einen Zeugen; verschiedene Längen werden abgelehnt. -/
def carryWitnesses (a : List (ℕ × ℕ)) (s : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | y :: t, i :: js => carryWitness a s y i && carryWitnesses a s t js
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Prüft den Transport von `s` in die durch `d` bezeichnete Zielmenge. -/
def carryAt (a : List (ℕ × ℕ)) (s : Lines) (ts : List Lines) (d : Dest) : Bool :=
  match ts[d.1]? with
  | some t => carryWitnesses a s t d.2
  | none => false

/-- Ein gültiger Index liefert ein passendes Paar der Wirkung. -/
theorem carryWitness_sound {a : List (ℕ × ℕ)} {s : List ℕ} {y i : ℕ}
    (h : carryWitness a s y i = true) :
    (a.any fun p => p.2 == y && s.contains p.1) = true := by
  cases hp : a[i]? with
  | none => simp [carryWitness, hp] at h
  | some p =>
    simp only [carryWitness, hp] at h
    exact List.any_eq_true.mpr ⟨p, List.mem_of_getElem? hp, h⟩

/-- Gültige Zeugen für alle Masken ergeben den Transport der ganzen Menge. -/
theorem carryWitnesses_sound {a : List (ℕ × ℕ)} {s : List ℕ} :
    ∀ (t js : List ℕ), carryWitnesses a s t js = true → carries a s t = true
  | [], [], _ => rfl
  | y :: t, i :: js, h => by
    simp only [carryWitnesses, Bool.and_eq_true] at h
    simp only [carries, List.all_cons, Bool.and_eq_true]
    exact ⟨carryWitness_sound h.1, carryWitnesses_sound t js h.2⟩
  | [], _ :: _, h => by simp [carryWitnesses] at h
  | _ :: _, [], h => by simp [carryWitnesses] at h

/-- Der indizierte Test liefert die bezeichnete Zielmenge selbst als Zeugen. -/
theorem carryAt_exists {a : List (ℕ × ℕ)} {s : Lines} {ts : List Lines} {d : Dest}
    (h : carryAt a s ts d = true) :
    ∃ t, ts[d.1]? = some t ∧ carries a s t = true := by
  cases ht : ts[d.1]? with
  | none => simp [carryAt, ht] at h
  | some t =>
    simp only [carryAt, ht] at h
    exact ⟨t, rfl, carryWitnesses_sound t d.2 h⟩

/-- Der indizierte Test ist korrekt für die ursprüngliche Suche. -/
theorem carryAt_sound {a : List (ℕ × ℕ)} {s : Lines} {ts : List Lines} {d : Dest}
    (h : carryAt a s ts d = true) : ts.any (carries a s) = true := by
  obtain ⟨t, ht, hc⟩ := carryAt_exists h
  exact List.any_eq_true.mpr ⟨t, List.mem_of_getElem? ht, hc⟩

end Gruppen2048.PC.Mark
