module

public import Gruppen2048.PcJourney

/-!
# Nachschlagebäume für Maskenwege

Eine Wirkung auf Masken wird hier als nicht abhängiger Binärbaum gespeichert.
Das Nachschlagen folgt einem einzigen Pfad von der Wurzel zu einem Blatt und
ist bei ausgeglichenen Bäumen logarithmisch in der Anzahl der Einträge.

Jedes Blatt nennt zusätzlich die Stelle seines Eintrags in der ursprünglichen
Tabelle. Die Korrektheit benötigt deshalb keine Annahme über die Sortierung:
Ein falsch angeordneter Baum findet höchstens zu wenige Einträge, aber niemals
einen falschen.
-/

@[expose] public section

namespace Gruppen2048.PC.Journey

/-- Binärer Suchbaum für eine Wirkung. Ein Blatt `leaf x y i` steht für den
Eintrag `(x, y)` an der Stelle `i` der zugrunde liegenden Tabelle. -/
inductive Branch where
  | leaf (x y i : ℕ)
  | fork (pivot : ℕ) (l r : Branch)

/-- Nachschlagen im Baum: Werte unterhalb der Trennstelle gehen nach links,
alle übrigen nach rechts. Am Blatt wird auf genaue Gleichheit geprüft. -/
def Branch.lookup : Branch → Action
  | .leaf x y _ => fun n => if n = x then some y else none
  | .fork p l r => fun n =>
    if n < p then Branch.lookup l n else Branch.lookup r n

/-- Jedes Blatt muss mit dem Eintrag an seiner angegebenen Stelle
übereinstimmen. An den Gabelungen werden nur die Teilbäume geprüft. -/
def Branch.valid (a : Mark.FastLine) : Branch → Bool
  | .leaf x y i => a i == some (x, y)
  | .fork _ l r => Branch.valid a l && Branch.valid a r

/-- Ein geprüfter Baum liefert nur Paare, die in der Tabelle vorkommen.
Über die Trennstellen wird nichts vorausgesetzt. -/
theorem Branch.verified {b : Branch} {a : Mark.FastLine} {xs : List (ℕ × ℕ)}
    (ha : Mark.LookupOf a xs) (hb : b.valid a = true) :
    Verified b.lookup xs := by
  induction b with
  | leaf x y i =>
    intro u v huv
    have hb' : (a i == some (x, y)) = true := hb
    have hi : a i = some (x, y) := eq_of_beq hb'
    have hx : xs[i]? = some (x, y) := (ha i).symm.trans hi
    have hu : (if u = x then some y else none) = some v := huv
    by_cases h : u = x
    · rw [ite_eq_left h] at hu
      cases hu
      subst h
      exact List.mem_of_getElem? hx
    · rw [ite_eq_right h] at hu
      cases hu
  | fork p l r ihl ihr =>
    have hb' : (Branch.valid a l && Branch.valid a r) = true := hb
    simp only [Bool.and_eq_true] at hb'
    intro u v huv
    have hu : (if u < p then Branch.lookup l u else Branch.lookup r u) = some v := huv
    by_cases h : u < p
    · rw [ite_eq_left h] at hu
      exact ihl hb'.1 u v hu
    · rw [ite_eq_right h] at hu
      exact ihr hb'.2 u v hu

/-- Prüft eine Liste von Bäumen stellenweise gegen eine Tabelle.
Verschiedene Längen werden abgelehnt. -/
def validate : List Branch → Mark.FastTable → Bool
  | [], [] => true
  | b :: bs, f :: fs => Branch.valid f b && validate bs fs
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Die leere Liste von Wirkungen ist immer zulässig. -/
theorem Acts.nil {as : Mark.LineTable} : Acts [] as := by
  intro f hf
  cases hf

/-- Eine geprüfte Wirkung darf vorne ergänzt werden. -/
theorem Acts.cons {f : Action} {fs : List Action} {a : List (ℕ × ℕ)}
    {as : Mark.LineTable} (ha : a ∈ as) (hf : Verified f a) (hs : Acts fs as) :
    Acts (f :: fs) as := by
  intro g hg
  rcases List.mem_cons.mp hg with h | h
  · subst h
    exact ⟨a, ha, hf⟩
  · exact hs g h

/-- Zulässige Wirkungen bleiben zulässig, wenn die Tabelle wächst. -/
theorem Acts.mono {fs : List Action} {as cs : Mark.LineTable}
    (h : Acts fs as) (hac : ∀ a ∈ as, a ∈ cs) : Acts fs cs := by
  intro f hf
  obtain ⟨a, ha, hv⟩ := h f hf
  exact ⟨a, hac a ha, hv⟩

/-- Sonderfall von `Acts.mono` für eine einzelne zusätzliche Zeile. -/
theorem Acts.weaken {fs : List Action} {as : Mark.LineTable}
    (h : Acts fs as) (a : List (ℕ × ℕ)) : Acts fs (a :: as) :=
  h.mono fun _ hc => List.mem_cons.mpr (Or.inr hc)

/-- Schrittweiser Aufbau mit einem geprüften Baum als neuer Wirkung. -/
theorem Acts.consBranch {b : Branch} {f : Mark.FastLine} {fs : List Action}
    {a : List (ℕ × ℕ)} {as : Mark.LineTable} (ha : a ∈ as)
    (hf : Mark.LookupOf f a) (hb : b.valid f = true) (hs : Acts fs as) :
    Acts (b.lookup :: fs) as :=
  Acts.cons ha (Branch.verified hf hb) hs

/-- Besteht eine Liste von Bäumen die Prüfung gegen eine passende Tabelle,
so sind alle ihre Nachschlagefunktionen zulässige Wirkungen. -/
theorem acts_of_validate {bs : List Branch} {fs : Mark.FastTable}
    {as : Mark.LineTable} (hf : Mark.GoodTable fs as)
    (hc : validate bs fs = true) : Acts (bs.map Branch.lookup) as := by
  unfold Mark.GoodTable at hf
  induction hf generalizing bs with
  | nil =>
    cases bs with
    | nil => exact Acts.nil
    | cons b bs =>
      have h : false = true := hc
      cases h
  | @cons f a fs as hl hs ih =>
    cases bs with
    | nil =>
      have h : false = true := hc
      cases h
    | cons b bs =>
      have hc' : (Branch.valid f b && validate bs fs) = true := hc
      simp only [Bool.and_eq_true] at hc'
      have ht : Acts (bs.map Branch.lookup) as := by
        apply ih
        exact hc'.2
      rw [List.map_cons]
      exact Acts.consBranch (List.mem_cons.mpr (Or.inl rfl)) hl hc'.1 (ht.weaken a)

end Gruppen2048.PC.Journey
