module

public import Gruppen2048.PcFastIndex

/-!
# Zusammenfassungen von Suchbäumen mit konkreten Längen

`Reads t xs n` besagt, dass der Baum `t` genau die Einträge der Liste `xs`
liefert und dass `xs` die Länge `n` hat. Die Länge steht als eigene Zahl in
der Aussage. Beim Zusammensetzen zweier Teilbäume ist deshalb nur eine
Gleichung `n = a + b` zwischen konkreten Zahlen zu prüfen; die Listen selbst
werden dabei nicht noch einmal durchlaufen.

* `Reads.leaf`: Ein Blatt stellt seine Liste dar.
* `Reads.join`: Zwei Teilbäume stellen zusammen die Verkettung dar.
* `Reads.sound`: Unterhalb der Länge stimmt `IndexTree.read` mit dem
  Listenzugriff `xs[i]!` überein.

Alle Aussagen liegen im Namensraum `Gruppen2048.PcBalancedIndex`, damit die
Punktschreibweise `t.read` für `IndexTree` verfügbar ist.
-/

@[expose] public section

namespace Gruppen2048.PcBalancedIndex

/-- Der Baum `t` stellt die Liste `xs` dar, und `xs` hat die Länge `n`. -/
structure Reads {α : Type} (t : IndexTree α) (xs : List α) (n : ℕ) : Prop where
  /-- Die Liste hat die angegebene Länge. -/
  len : xs.length = n
  /-- Das Nachschlagen im Baum stimmt mit dem Listenzugriff überein. -/
  get : ∀ i, t.lookup i = xs[i]?

/-- Ein Blatt stellt seine eigene Liste dar. -/
theorem Reads.leaf {α : Type} {xs : List α} {n : ℕ} (h : xs.length = n) :
    Reads (.leaf xs) xs n :=
  ⟨h, fun _ => rfl⟩

/-- Stellen `l` und `r` die Listen `xs` und `ys` dar, so stellt der Knoten
mit der Schnittstelle `a` die Verkettung dar. Der Zugriff folgt aus
`lookup_split`. -/
theorem Reads.join {α : Type} {l r : IndexTree α} {xs ys : List α} {a b : ℕ}
    (n : ℕ) (hl : Reads l xs a) (hr : Reads r ys b) (he : n = a + b) :
    Reads (.node a l r) (xs ++ ys) n := by
  -- Die ersten `a` Einträge der Verkettung bilden `xs`.
  have htake : (xs ++ ys).take a = xs := by
    rw [← hl.len]
    simp
  -- Der Rest nach `a` Einträgen ist `ys`.
  have hdrop : (xs ++ ys).drop a = ys := by
    rw [← hl.len]
    simp
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hl.len, hr.len, he]
  · intro i
    refine lookup_split a (xs ++ ys) l r ?_ ?_ i
    · intro j
      rw [htake]
      exact hl.get j
    · intro j
      rw [hdrop]
      exact hr.get j

/-- Zugriff mit Standardwert: Außerhalb des Baums wird `default` geliefert. -/
def IndexTree.read {α : Type} [Inhabited α] (t : IndexTree α) (i : ℕ) : α :=
  (t.lookup i).getD default

/-- Unterhalb der Länge liefert `read` den Eintrag der dargestellten Liste. -/
theorem Reads.sound {α : Type} [Inhabited α] {t : IndexTree α} {xs : List α}
    {n : ℕ} (h : Reads t xs n) : ∀ i < n, t.read i = xs[i]! := by
  intro i hlt
  have hi : i < xs.length := by
    rw [h.len]
    exact hlt
  -- Der Zugriff im Baum trifft einen vorhandenen Eintrag.
  have hs : t.lookup i = some (xs[i]'hi) :=
    (h.get i).trans (List.getElem?_eq_getElem hi)
  have hr : t.read i = xs[i]'hi :=
    congrArg (fun o : Option α => o.getD default) hs
  exact hr.trans (getElem!_pos xs i hi).symm

end Gruppen2048.PcBalancedIndex
