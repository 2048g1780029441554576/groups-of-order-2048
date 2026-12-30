module

public import Gruppen2048.PcIndexedCarry

/-!
# Balancierter Index für wiederholtes Nachschlagen

Der Zugriff `xs[i]?` läuft im Kern linear durch die Liste. Hier wird die
Liste einmal in einen balancierten Binärbaum zerlegt; jeder Zugriff folgt
danach nur noch einem Pfad logarithmischer Länge.

Für den Kern ist dabei wichtig:

* Der Baum `build 11 xs.length xs` hängt nicht vom Index ab. Seine
  Normalform und die seiner Teilbäume können deshalb bei allen Zugriffen
  auf dieselbe Liste aus dem Zwischenspeicher des Kerns kommen.
* Die Länge wird nur an der Wurzel bestimmt und dann halbiert
  weitergereicht.
* Vergleiche und Differenzen benutzen direkt `Nat.ble`, `Nat.sub` und
  `Nat.div`, die der Kern auf Literalen beschleunigt auswertet.

Die Korrektheit gilt für jeden Brennstoff und jede Längenangabe. Zu kleine
Werte machen den Zugriff nur langsamer, nie falsch.

Der Baum liegt in `Gruppen2048.PcBalancedIndex`, die Schnittstelle
`takeIndex` und `takeIndex_eq` in `Gruppen2048.PC.Mark`.
-/

@[expose] public section

namespace Gruppen2048.PcBalancedIndex

/-- Binärbaum mit Listen an den Blättern. Ein Knoten speichert die Größe
seines linken Teilbaums. -/
inductive IndexTree (α : Type) : Type where
  | leaf (xs : List α) : IndexTree α
  | node (k : ℕ) (l r : IndexTree α) : IndexTree α

/-- Nachschlagen: Indizes ab `k` gehen verschoben nach rechts, die übrigen
unverändert nach links. -/
def IndexTree.lookup {α : Type} : IndexTree α → ℕ → Option α
  | .leaf xs, i => xs[i]?
  | .node k l r, i =>
      cond (Nat.ble k i) (r.lookup (Nat.sub i k)) (l.lookup i)

/-- Aufbau durch Halbieren. Das erste Argument ist der Brennstoff, das zweite
die Länge der Liste. Bei Länge höchstens zwei entsteht ein Blatt. -/
def build {α : Type} : ℕ → ℕ → List α → IndexTree α
  | 0, _, xs => .leaf xs
  | f + 1, n, xs =>
      cond (Nat.ble n 2)
        (.leaf xs)
        (.node (Nat.div n 2)
          (build f (Nat.div n 2) (xs.take (Nat.div n 2)))
          (build f (Nat.sub n (Nat.div n 2)) (xs.drop (Nat.div n 2))))

/-- Rechenregel für das Nachschlagen in einem Knoten. -/
theorem lookup_node {α : Type} (k : ℕ) (l r : IndexTree α) (i : ℕ) :
    (IndexTree.node k l r).lookup i =
      cond (Nat.ble k i) (r.lookup (Nat.sub i k)) (l.lookup i) := rfl

/-- Rechenregel für einen Schritt des Aufbaus. -/
theorem build_succ {α : Type} (f n : ℕ) (xs : List α) :
    build (f + 1) n xs =
      cond (Nat.ble n 2)
        (.leaf xs)
        (.node (Nat.div n 2)
          (build f (Nat.div n 2) (xs.take (Nat.div n 2)))
          (build f (Nat.sub n (Nat.div n 2)) (xs.drop (Nat.div n 2)))) := rfl

/-- Stellen die Teilbäume die ersten `k` Einträge und den Rest von `xs` dar,
so stellt der Knoten ganz `xs` dar. Die Schnittstelle `k` ist beliebig. -/
theorem lookup_split {α : Type} (k : ℕ) (xs : List α) (l r : IndexTree α)
    (hl : ∀ i : ℕ, l.lookup i = (xs.take k)[i]?)
    (hr : ∀ i : ℕ, r.lookup i = (xs.drop k)[i]?) (i : ℕ) :
    (IndexTree.node k l r).lookup i = xs[i]? := by
  rw [lookup_node]
  cases h : Nat.ble k i with
  | true =>
    have hk : k ≤ i := Nat.le_of_ble_eq_true h
    change r.lookup (i - k) = xs[i]?
    rw [hr, List.getElem?_drop, Nat.add_sub_of_le hk]
  | false =>
    have hk : i < k := Nat.lt_of_not_le fun hle =>
      absurd (h.symm.trans (Nat.ble_eq_true_of_le hle)) (by decide)
    change l.lookup i = xs[i]?
    rw [hl, List.getElem?_take, if_pos hk]

/-- Der aufgebaute Baum liefert dieselben Einträge wie die Liste, für jeden
Brennstoff `f` und jede Längenangabe `n`. -/
theorem lookup_build {α : Type} (f : ℕ) :
    ∀ (n : ℕ) (xs : List α) (i : ℕ), (build f n xs).lookup i = xs[i]? := by
  induction f with
  | zero =>
    intro n xs i
    rfl
  | succ f ih =>
    intro n xs i
    rw [build_succ]
    cases Nat.ble n 2 with
    | true => rfl
    | false =>
      exact lookup_split (Nat.div n 2) xs _ _ (ih _ _) (ih _ _) i

end Gruppen2048.PcBalancedIndex

namespace Gruppen2048.PC.Mark

/-- Zugriff auf den Eintrag `i` von `xs` über den balancierten Baum. Der
Brennstoff 11 reicht bis zur Länge 4096 für Blätter mit höchstens zwei
Einträgen; längere Listen bleiben korrekt, haben aber größere Blätter. -/
def takeIndex {α : Type} (xs : List α) (i : ℕ) : Option α :=
  (Gruppen2048.PcBalancedIndex.build 11 xs.length xs).lookup i

/-- Der Zugriff über den Baum stimmt mit dem gewöhnlichen Zugriff überein. -/
theorem takeIndex_eq {α : Type} (xs : List α) (i : ℕ) :
    takeIndex xs i = xs[i]? :=
  Gruppen2048.PcBalancedIndex.lookup_build 11 xs.length xs i

end Gruppen2048.PC.Mark
