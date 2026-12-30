module

public import Gruppen2048.PcIndexedTrap
public import Gruppen2048.PcRankCert

/-!
# Bahnschranken mit expliziten Zeugen

Der Test `orbitBound` sucht über `trapped` zu jeder Maskenmenge und jeder
Wirkung ein Ziel in der Bahntabelle. Hier wird diese Suche für eine ganze
Liste von Vertretern durch mitgelieferte Zeugentabellen ersetzt. Bahnen und
Zeugentabellen werden strukturell und im Gleichschritt durchlaufen; bei
abweichenden Längen schlägt der Test fehl. Alle übrigen Teiltests von
`orbitBound` bleiben unverändert erhalten.
-/

@[expose] public section

namespace Gruppen2048.PC

open Mark

/-- Variante von `orbitBound`, die die Abgeschlossenheit der Bahn an einer
expliziten Zeugentabelle prüft. -/
def orbitBoundAt (k : ℕ) (vs : List ℕ) (as : LineTable)
    (o : List ℕ × List Lines) (routes : List (List Dest)) : Bool :=
  decide (o.1.length = k) && ((combos o.1).tail.all (vs.contains ·)) &&
    trappedAt vs as o.2 o.1 routes && o.2.all (inBound k o.1)

/-- Prüft jede Bahn der Liste mit ihrer eigenen Zeugentabelle.
In jedem Schritt werden genau eine Bahn und eine Tabelle verbraucht. -/
def orbitBoundsAt (k : ℕ) (vs : List ℕ) (as : LineTable) :
    List (List ℕ × List Lines) → List (List (List Dest)) → Bool
  | [], [] => true
  | o :: os, r :: steps => orbitBoundAt k vs as o r && orbitBoundsAt k vs as os steps
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Der Test einer Bahn mit Zeugen impliziert den ursprünglichen Test. -/
theorem orbitBoundAt_sound {k : ℕ} {vs : List ℕ} {as : LineTable}
    {o : List ℕ × List Lines} {routes : List (List Dest)}
    (h : orbitBoundAt k vs as o routes = true) : orbitBound k vs as o = true := by
  simp only [orbitBoundAt, Bool.and_eq_true] at h
  simp only [orbitBound, Bool.and_eq_true]
  exact ⟨⟨h.1.1, trappedAt_sound h.1.2⟩, h.2⟩

/-- Der Listentest mit Zeugen impliziert `orbitBound` für sämtliche Bahnen. -/
theorem orbitBoundsAt_sound {k : ℕ} {vs : List ℕ} {as : LineTable}
    {os : List (List ℕ × List Lines)} {steps : List (List (List Dest))}
    (h : orbitBoundsAt k vs as os steps = true) :
    os.all (orbitBound k vs as) = true := by
  induction os generalizing steps with
  | nil => rfl
  | cons o os ih =>
    cases steps with
    | nil => simp [orbitBoundsAt] at h
    | cons r steps =>
      simp only [orbitBoundsAt, Bool.and_eq_true] at h
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨orbitBoundAt_sound h.1, ih h.2⟩

/-- Ein erfolgreicher Listentest erzwingt gleich viele Bahnen und Tabellen. -/
theorem orbitBoundsAt_length {k : ℕ} {vs : List ℕ} {as : LineTable}
    {os : List (List ℕ × List Lines)} {steps : List (List (List Dest))}
    (h : orbitBoundsAt k vs as os steps = true) : os.length = steps.length := by
  induction os generalizing steps with
  | nil =>
    cases steps with
    | nil => rfl
    | cons r steps => simp [orbitBoundsAt] at h
  | cons o os ih =>
    cases steps with
    | nil => simp [orbitBoundsAt] at h
    | cons r steps =>
      simp only [orbitBoundsAt, Bool.and_eq_true] at h
      simp only [List.length_cons, ih h.2]

/-- Punktweise Fassung: Jede Bahn der geprüften Liste erfüllt `orbitBound`. -/
theorem orbitBoundsAt_mem {k : ℕ} {vs : List ℕ} {as : LineTable}
    {os : List (List ℕ × List Lines)} {steps : List (List (List Dest))}
    (h : orbitBoundsAt k vs as os steps = true)
    {o : List ℕ × List Lines} (ho : o ∈ os) : orbitBound k vs as o = true :=
  List.all_eq_true.mp (orbitBoundsAt_sound h) o ho

/-- Jeder Vertreter der geprüften Liste ist eine gute Basis. -/
theorem orbitBoundsAt_good {k : ℕ} {vs : List ℕ} {as : LineTable}
    {os : List (List ℕ × List Lines)} {steps : List (List (List Dest))}
    (h : orbitBoundsAt k vs as os steps = true)
    {bs : List ℕ} {ts : List Lines} (ho : (bs, ts) ∈ os) : GoodBasis k vs bs :=
  orbitBound_good (orbitBoundsAt_mem h ho)

end Gruppen2048.PC
