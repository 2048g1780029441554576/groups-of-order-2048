module

public import Gruppen2048.PcBalancedIndex
public import Gruppen2048.PcIndexedSep

/-!
# Zeugenprüfung mit balanciertem Nachschlagen

Die Tests `carryWitnesses`, `carryAt`, `trappedRow`, `trappedRows` und
`trappedAt` greifen mit `xs[i]?` in linearer Zeit auf ihre Listen zu. Hier
wird jeder dieser Zugriffe durch `takeIndex` ersetzt. Die Varianten stimmen
als boolesche Funktionen mit den ursprünglichen Tests überein, sodass sich
alle Korrektheitssätze durch Umschreiben übertragen.

Alle Deklarationen liegen wie die ursprünglichen Tests im Namensraum
`Gruppen2048.PC.Mark`.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Variante von `carryWitness`, die das Paar mit `takeIndex` nachschlägt. -/
def treeWitness (a : List (ℕ × ℕ)) (s : List ℕ) (y i : ℕ) : Bool :=
  match takeIndex a i with
  | some p => p.2 == y && s.contains p.1
  | none => false

/-- Variante von `carryWitnesses`: Jede Maske hat genau einen Zeugen,
verschiedene Längen werden abgelehnt. -/
def treeWitnesses (a : List (ℕ × ℕ)) (s : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | y :: t, i :: js => treeWitness a s y i && treeWitnesses a s t js
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Variante von `carryAt`, die auch die Zielmenge mit `takeIndex` nachschlägt. -/
def treeCarryAt (a : List (ℕ × ℕ)) (s : Lines) (ts : List Lines) (d : Dest) : Bool :=
  match takeIndex ts d.1 with
  | some t => treeWitnesses a s t d.2
  | none => false

/-- Variante von `trappedRow`: prüft für eine feste Maskenmenge `s` jede
Wirkung mit ihrem Zeugen. -/
def treeTrappedRow (s : Lines) (ts : List Lines) :
    List (List (ℕ × ℕ)) → List Dest → Bool
  | [], [] => true
  | a :: as, d :: ds => treeCarryAt a s ts d && treeTrappedRow s ts as ds
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Variante von `trappedRows`: prüft jede Maskenmenge der Restliste mit
ihrer Zeugenzeile bei unveränderter Zieltabelle `ts`. -/
def treeTrappedRows (vs : List ℕ) (as : LineTable) (ts : List Lines) :
    List Lines → List (List Dest) → Bool
  | [], [] => true
  | s :: ss, r :: routes =>
    (s.all (vs.contains ·) && treeTrappedRow s ts as r) &&
      treeTrappedRows vs as ts ss routes
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Variante von `trappedAt` mit balanciertem Nachschlagen aller Zeugen. -/
def treeTrappedAt (vs : List ℕ) (as : LineTable) (ts : List Lines) (bs : List ℕ)
    (routes : List (List Dest)) : Bool :=
  ts.any (fun s => s.all ((combos bs).tail.contains ·)) &&
    treeTrappedRows vs as ts ts routes

/-- Beide Einzeltests stimmen überein. -/
private theorem treeWitness_eq (a : List (ℕ × ℕ)) (s : List ℕ) (y i : ℕ) :
    treeWitness a s y i = carryWitness a s y i := by
  cases hp : a[i]? with
  | none =>
    have h : takeIndex a i = none := (takeIndex_eq a i).trans hp
    simp only [treeWitness, carryWitness, h, hp]
  | some p =>
    have h : takeIndex a i = some p := (takeIndex_eq a i).trans hp
    simp only [treeWitness, carryWitness, h, hp]

/-- Die Zeugenprüfung mit `takeIndex` stimmt mit der ursprünglichen überein. -/
theorem treeWitnesses_eq (a : List (ℕ × ℕ)) (s t : List ℕ) (is : List ℕ) :
    treeWitnesses a s t is = carryWitnesses a s t is := by
  induction t generalizing is with
  | nil =>
    cases is with
    | nil => simp only [treeWitnesses, carryWitnesses]
    | cons i js => simp only [treeWitnesses, carryWitnesses]
  | cons y t ih =>
    cases is with
    | nil => simp only [treeWitnesses, carryWitnesses]
    | cons i js => simp only [treeWitnesses, carryWitnesses, treeWitness_eq, ih]

/-- Beide Tests für den Transport in eine bezeichnete Zielmenge stimmen überein. -/
private theorem treeCarryAt_eq (a : List (ℕ × ℕ)) (s : Lines) (ts : List Lines)
    (d : Dest) : treeCarryAt a s ts d = carryAt a s ts d := by
  cases ht : ts[d.1]? with
  | none =>
    have h : takeIndex ts d.1 = none := (takeIndex_eq ts d.1).trans ht
    simp only [treeCarryAt, carryAt, h, ht]
  | some t =>
    have h : takeIndex ts d.1 = some t := (takeIndex_eq ts d.1).trans ht
    simp only [treeCarryAt, carryAt, h, ht, treeWitnesses_eq]

/-- Beide Zeilentests stimmen überein; Induktion über die Liste der Wirkungen. -/
private theorem treeTrappedRow_eq (s : Lines) (ts : List Lines)
    (as : List (List (ℕ × ℕ))) (ds : List Dest) :
    treeTrappedRow s ts as ds = trappedRow s ts as ds := by
  induction as generalizing ds with
  | nil =>
    cases ds with
    | nil => simp only [treeTrappedRow, trappedRow]
    | cons d ds => simp only [treeTrappedRow, trappedRow]
  | cons a as ih =>
    cases ds with
    | nil => simp only [treeTrappedRow, trappedRow]
    | cons d ds => simp only [treeTrappedRow, trappedRow, treeCarryAt_eq, ih]

/-- Beide Tabellentests stimmen überein; Induktion über die Restliste. -/
private theorem treeTrappedRows_eq (vs : List ℕ) (as : LineTable) (ts : List Lines)
    (ss : List Lines) (routes : List (List Dest)) :
    treeTrappedRows vs as ts ss routes = trappedRows vs as ts ss routes := by
  induction ss generalizing routes with
  | nil =>
    cases routes with
    | nil => simp only [treeTrappedRows, trappedRows]
    | cons r routes => simp only [treeTrappedRows, trappedRows]
  | cons s ss ih =>
    cases routes with
    | nil => simp only [treeTrappedRows, trappedRows]
    | cons r routes =>
      simp only [treeTrappedRows, trappedRows, treeTrappedRow_eq, ih]

/-- Der Bahntest mit `takeIndex` stimmt mit `trappedAt` überein. -/
theorem treeTrappedAt_eq (vs : List ℕ) (as : LineTable) (ts : List Lines)
    (bs : List ℕ) (routes : List (List Dest)) :
    treeTrappedAt vs as ts bs routes = trappedAt vs as ts bs routes := by
  simp only [treeTrappedAt, trappedAt, treeTrappedRows_eq]

end Gruppen2048.PC.Mark
