module

public import Gruppen2048.PcFastInterface

/-!
# Ausgeschriebene Suchbäume mit geprüfter Form

`build` erzeugt den Suchbaum erst im Kern aus der Liste. Hier wird der Baum
stattdessen als fertiges Literal angegeben. Zu prüfen sind dann nur noch:

* `t.valid = true`: An jedem Knoten stimmt die gespeicherte Größe mit der
  Größe des linken Teilbaums überein.
* `t.flat = xs`: Die Blätter ergeben von links nach rechts die Liste.

Beide Prüfungen fallen pro Tabelle einmal an. Danach liefert
`IndexTree.lookupOf` die Korrektheit aller Zugriffe, ohne dass die Tabelle
in den Beweisen noch einmal entfaltet wird.
-/

@[expose] public section

namespace Gruppen2048.PcBalancedIndex

/-- Die dargestellte Liste: alle Blätter von links nach rechts. -/
def IndexTree.flat {α : Type} : IndexTree α → List α
  | .leaf xs => xs
  | .node _ l r => l.flat ++ r.flat

/-- Die Größe des Baums. An Knoten wird die gespeicherte Größe des linken
Teilbaums benutzt, daher wird nur der rechte Rand durchlaufen. -/
def IndexTree.extent {α : Type} : IndexTree α → ℕ
  | .leaf xs => xs.length
  | .node k _ r => k + r.extent

/-- Formprüfung: Jeder Knoten speichert die Größe seines linken Teilbaums. -/
def IndexTree.valid {α : Type} : IndexTree α → Bool
  | .leaf _ => true
  | .node k l r => k == l.extent && l.valid && r.valid

/-- Rechenregel für die Liste eines Knotens. -/
theorem IndexTree.flat_node {α : Type} (k : ℕ) (l r : IndexTree α) :
    (IndexTree.node k l r).flat = l.flat ++ r.flat := rfl

/-- Rechenregel für die Größe eines Knotens. -/
theorem IndexTree.extent_node {α : Type} (k : ℕ) (l r : IndexTree α) :
    (IndexTree.node k l r).extent = k + r.extent := rfl

/-- Zerlegung der Formprüfung an einem Knoten. -/
theorem IndexTree.valid_node {α : Type} {k : ℕ} {l r : IndexTree α}
    (h : (IndexTree.node k l r).valid = true) :
    k = l.extent ∧ l.valid = true ∧ r.valid = true := by
  have h' : (k == l.extent && l.valid && r.valid) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- Bei gültiger Form ist die Größe die Länge der dargestellten Liste. -/
theorem IndexTree.extent_eq_length {α : Type} {t : IndexTree α} :
    t.valid = true → t.extent = t.flat.length := by
  induction t with
  | leaf xs =>
    intro _
    rfl
  | node k l r ihl ihr =>
    intro hv
    obtain ⟨hk, hl, hr⟩ := IndexTree.valid_node hv
    rw [IndexTree.extent_node, IndexTree.flat_node, List.length_append,
      hk, ihl hl, ihr hr]

/-- Der Anfang einer Verkettung in der Länge des ersten Teils. -/
theorem take_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).take xs.length = xs := by
  simp

/-- Der Rest einer Verkettung nach der Länge des ersten Teils. -/
theorem drop_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).drop xs.length = ys := by
  simp

/-- Bei gültiger Form liefert der Baum die Einträge seiner Liste. Der
Knotenfall folgt aus `lookup_split`. -/
theorem IndexTree.lookup_eq_flat {α : Type} {t : IndexTree α} :
    t.valid = true → ∀ i : ℕ, t.lookup i = t.flat[i]? := by
  induction t with
  | leaf xs =>
    intro _ i
    rfl
  | node k l r ihl ihr =>
    intro hv i
    obtain ⟨hk, hl, hr⟩ := IndexTree.valid_node hv
    have hlen : k = l.flat.length :=
      hk.trans (IndexTree.extent_eq_length hl)
    have htake : (l.flat ++ r.flat).take k = l.flat := by
      rw [hlen]
      exact take_length_append l.flat r.flat
    have hdrop : (l.flat ++ r.flat).drop k = r.flat := by
      rw [hlen]
      exact drop_length_append l.flat r.flat
    rw [IndexTree.flat_node]
    refine lookup_split k (l.flat ++ r.flat) l r ?_ ?_ i
    · intro j
      rw [htake]
      exact ihl hl j
    · intro j
      rw [hdrop]
      exact ihr hr j

/-- Hauptsatz: Ein Baum mit geprüfter Form und Liste `xs` ist ein korrekter
Zugriff auf `xs`. -/
theorem IndexTree.lookupOf {α : Type} {t : IndexTree α} {xs : List α}
    (hv : t.valid = true) (he : t.flat = xs) :
    Gruppen2048.PC.Mark.LookupOf t.lookup xs := by
  subst he
  intro i
  exact IndexTree.lookup_eq_flat hv i

end Gruppen2048.PcBalancedIndex
