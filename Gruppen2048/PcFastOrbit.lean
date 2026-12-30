module

public import Gruppen2048.PcFastInterface

/-!
# Bahntest mit schnellem Nachschlagen

Die Tests `carryAt`, `trappedRow` und `trappedRows` greifen auf ihre Listen
mit `xs[i]?` zu. Hier werden diese Zugriffe durch beliebige Funktionen
ersetzt, die nach `LookupOf` dieselben Werte liefern. Auch die Zugehörigkeit
der Masken zur Grundliste wird nicht mehr gesucht, sondern an expliziten
Indizes nachgeschlagen.

Der Transporttest und der Zeilentest stimmen mit den ursprünglichen Tests
überein. Der Tabellentest impliziert den ursprünglichen Test `trappedRows`.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Prüft für jede Maske `y`, dass `f` am zugehörigen Index den Wert `y`
liefert. Verschiedene Längen werden abgelehnt. -/
def lineMembers (f : ℕ → Option ℕ) : Lines → List ℕ → Bool
  | [], [] => true
  | y :: s, i :: js => (f i == some y) && lineMembers f s js
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Gültige Indizes belegen, dass alle Masken in der Grundliste liegen. -/
theorem lineMembers_sound {f : ℕ → Option ℕ} {vs : List ℕ} (h : LookupOf f vs)
    (s is' : List ℕ) (hc : lineMembers f s is' = true) :
    s.all (vs.contains ·) = true := by
  induction s generalizing is' with
  | nil => rfl
  | cons y s ih =>
    cases is' with
    | nil => simp [lineMembers] at hc
    | cons i js =>
      simp only [lineMembers, Bool.and_eq_true, beq_iff_eq] at hc
      -- Der Eintrag an der Stelle `i` ist genau die Maske `y`.
      have hi : vs[i]? = some y := (h i).symm.trans hc.1
      have hm : y ∈ vs := List.mem_of_getElem? hi
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨by simpa using hm, ih js hc.2⟩

/-- Variante von `carryAt`, die Zielmenge und Paare über Funktionen nachschlägt. -/
def fastCarryAt (f : FastLine) (s : Lines) (g : ℕ → Option Lines) (d : Dest) : Bool :=
  match g d.1 with
  | some t => fastWitnesses f s t d.2
  | none => false

/-- Der schnelle Transporttest stimmt mit `carryAt` überein. -/
theorem fastCarryAt_eq {f : FastLine} {a : List (ℕ × ℕ)} {g : ℕ → Option Lines}
    {ts : List Lines} (hf : LookupOf f a) (ht : LookupOf g ts) (s : Lines) (d : Dest) :
    fastCarryAt f s g d = carryAt a s ts d := by
  cases hd : ts[d.1]? with
  | none =>
    have hg : g d.1 = none := (ht d.1).trans hd
    simp only [fastCarryAt, carryAt, hg, hd]
  | some t =>
    have hg : g d.1 = some t := (ht d.1).trans hd
    simp only [fastCarryAt, carryAt, hg, hd, fastWitnesses_eq hf]

/-- Variante von `trappedRow`: prüft für eine feste Maskenmenge `s` jede
Wirkung der schnellen Tabelle mit ihrem Zeugen. -/
def fastTrappedRow (s : Lines) (g : ℕ → Option Lines) : FastTable → List Dest → Bool
  | [], [] => true
  | f :: fs, d :: ds => fastCarryAt f s g d && fastTrappedRow s g fs ds
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Der schnelle Zeilentest stimmt mit `trappedRow` überein; Induktion über
die gliedweise Übereinstimmung beider Tabellen. -/
theorem fastTrappedRow_eq {fs : FastTable} {as : LineTable} {g : ℕ → Option Lines}
    {ts : List Lines} (ha : GoodTable fs as) (ht : LookupOf g ts) (s : Lines)
    (ds : List Dest) : fastTrappedRow s g fs ds = trappedRow s ts as ds := by
  unfold GoodTable at ha
  induction ha generalizing ds with
  | nil =>
    cases ds with
    | nil => simp only [fastTrappedRow, trappedRow]
    | cons d ds => simp only [fastTrappedRow, trappedRow]
  | cons hf _ ih =>
    cases ds with
    | nil => simp only [fastTrappedRow, trappedRow]
    | cons d ds =>
      simp only [fastTrappedRow, trappedRow, fastCarryAt_eq hf ht, ih]

/-- Variante von `trappedRows`: Jede Maskenmenge wird mit ihrer Zeugenzeile
und ihrer Indexliste für die Grundliste geprüft. Verschiedene Längen werden
abgelehnt. -/
def fastTrappedRows (f : ℕ → Option ℕ) (fs : FastTable) (g : ℕ → Option Lines) :
    List Lines → List (List Dest) → List (List ℕ) → Bool
  | [], [], [] => true
  | s :: ss, r :: rs, i :: ix =>
    (lineMembers f s i && fastTrappedRow s g fs r) && fastTrappedRows f fs g ss rs ix
  | [], [], _ :: _ => false
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false

/-- Der schnelle Tabellentest ist korrekt: Er impliziert `trappedRows`. -/
theorem fastTrappedRows_sound {vs : List ℕ} {as : LineTable} {ts : List Lines}
    {f : ℕ → Option ℕ} {fs : FastTable} {g : ℕ → Option Lines}
    (hv : LookupOf f vs) (ha : GoodTable fs as) (ht : LookupOf g ts)
    (ss : List Lines) (rs : List (List Dest)) (ix : List (List ℕ))
    (hc : fastTrappedRows f fs g ss rs ix = true) :
    trappedRows vs as ts ss rs = true := by
  induction ss generalizing rs ix with
  | nil =>
    cases rs with
    | nil => simp only [trappedRows]
    | cons r rs => cases ix <;> simp [fastTrappedRows] at hc
  | cons s ss ih =>
    cases rs with
    | nil => cases ix <;> simp [fastTrappedRows] at hc
    | cons r rs =>
      cases ix with
      | nil => simp [fastTrappedRows] at hc
      | cons i ix =>
        simp only [fastTrappedRows, Bool.and_eq_true] at hc
        simp only [trappedRows, Bool.and_eq_true]
        exact ⟨⟨lineMembers_sound hv s i hc.1.1,
          (fastTrappedRow_eq ha ht s r).symm.trans hc.1.2⟩, ih rs ix hc.2⟩

end Gruppen2048.PC.Mark
