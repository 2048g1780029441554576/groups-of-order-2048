module

public import Gruppen2048.PcLayerMask

/-!
# Nichtleere XOR-Kombinationen

Die Liste `combos` beginnt stets mit der leeren Kombination `0`. Ihr Rest
besteht genau aus den Summen über nichtleere Teillisten der Erzeuger. Das
gilt auch dann, wenn eine nichtleere Teilliste selbst die Summe `0` hat.
Daraus folgt ein ausführbarer Test für alle nichtleeren Kombinationen.

Hinweis: `combos` muss über `Gruppen2048.PcLayerMask` transitiv sichtbar
sein; andernfalls ist das definierende Modul zusätzlich zu importieren.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Struktur der Liste `combos` -/

/-- Rekursionsgleichung von `combos` ohne lokale Definition. -/
theorem combos_cons_eq_append (a : ℕ) (as : List ℕ) :
    combos (a :: as) = combos as ++ (combos as).map (fun x => a ^^^ x) :=
  rfl

/-- Die Liste `combos l` ist nichtleer und beginnt mit `0`. -/
theorem exists_combos_eq_zero_cons (l : List ℕ) :
    ∃ ys : List ℕ, combos l = 0 :: ys := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨ys, h⟩ := ih
    refine ⟨ys ++ (combos as).map (fun x => a ^^^ x), ?_⟩
    rw [combos_cons_eq_append, h]
    rfl

/-- Rekursionsgleichung für den Rest von `combos`: Entfernt wird nur die
leere Kombination am Anfang. -/
theorem tail_combos_cons_eq_append (a : ℕ) (as : List ℕ) :
    (combos (a :: as)).tail =
      (combos as).tail ++ (combos as).map (fun x => a ^^^ x) := by
  obtain ⟨ys, h⟩ := exists_combos_eq_zero_cons as
  rw [combos_cons_eq_append, h]
  rfl

/-! ## Beschreibung durch Teillisten -/

/-- Die Elemente von `combos` sind genau die Summen über Teillisten. -/
theorem mem_combos_map {ι : Type} (b : ι → ℕ) (l : List ι) (x : ℕ) :
    x ∈ combos (l.map b) ↔ ∃ t : List ι, t.Sublist l ∧ maskSum b t = x := by
  induction l generalizing x with
  | nil =>
    constructor
    · intro h
      have h' : x ∈ ([0] : List ℕ) := h
      have hx : x = 0 := List.mem_singleton.mp h'
      exact ⟨[], List.Sublist.refl _, hx.symm⟩
    · rintro ⟨t, ht, rfl⟩
      have h0 : t = [] := List.sublist_nil.mp ht
      subst h0
      have h' : (0 : ℕ) ∈ ([0] : List ℕ) := List.mem_singleton.mpr rfl
      exact h'
  | cons i l ih =>
    rw [List.map_cons, combos_cons_eq_append, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · -- Der Erzeuger `i` wird nicht ausgewählt.
        obtain ⟨t, ht, hx⟩ := (ih x).mp h
        exact ⟨t, List.sublist_cons_iff.mpr (Or.inl ht), hx⟩
      · -- Der Erzeuger `i` wird ausgewählt.
        obtain ⟨t, ht, rfl⟩ := (ih y).mp hy
        exact ⟨i :: t, List.sublist_cons_iff.mpr (Or.inr ⟨t, rfl, ht⟩), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rcases List.sublist_cons_iff.mp ht with h | ⟨r, rfl, h⟩
      · exact Or.inl ((ih _).mpr ⟨t, h, rfl⟩)
      · exact Or.inr ⟨maskSum b r, (ih _).mpr ⟨r, h, rfl⟩, rfl⟩

/-- Der Rest von `combos` enthält genau die Summen über nichtleere
Teillisten. Der Wert `0` ist dabei zugelassen. -/
theorem mem_tail_combos_map {ι : Type} (b : ι → ℕ) (l : List ι) (x : ℕ) :
    x ∈ (combos (l.map b)).tail ↔
      ∃ t : List ι, t.Sublist l ∧ t ≠ [] ∧ maskSum b t = x := by
  induction l generalizing x with
  | nil =>
    constructor
    · intro h
      have h' : x ∈ ([] : List ℕ) := h
      simp at h'
    · rintro ⟨t, ht, hne, _⟩
      exact absurd (List.sublist_nil.mp ht) hne
  | cons i l ih =>
    rw [List.map_cons, tail_combos_cons_eq_append, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · obtain ⟨t, ht, hne, hx⟩ := (ih x).mp h
        exact ⟨t, List.sublist_cons_iff.mpr (Or.inl ht), hne, hx⟩
      · -- Hier darf die Teilliste `t` leer sein, denn `i` kommt hinzu.
        obtain ⟨t, ht, rfl⟩ := (mem_combos_map b l y).mp hy
        exact ⟨i :: t, List.sublist_cons_iff.mpr (Or.inr ⟨t, rfl, ht⟩),
          List.cons_ne_nil i t, rfl⟩
    · rintro ⟨t, ht, hne, rfl⟩
      rcases List.sublist_cons_iff.mp ht with h | ⟨r, rfl, h⟩
      · exact Or.inl ((ih _).mpr ⟨t, h, hne, rfl⟩)
      · exact Or.inr
          ⟨maskSum b r, (mem_combos_map b l _).mpr ⟨r, h, rfl⟩, rfl⟩

/-! ## Der ausführbare Test -/

/-- Der boolesche Test auf dem Rest von `combos` prüft das Prädikat genau
für die Summen über alle nichtleeren Teillisten. -/
theorem all_combos_iff {ι : Type} (b : ι → ℕ) (l : List ι) (p : ℕ → Bool) :
    (combos (l.map b)).tail.all p = true ↔
      ∀ t : List ι, t.Sublist l → t ≠ [] → p (maskSum b t) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h t ht hne
    exact h _ ((mem_tail_combos_map b l _).mpr ⟨t, ht, hne, rfl⟩)
  · intro h x hx
    obtain ⟨t, ht, hne, rfl⟩ := (mem_tail_combos_map b l x).mp hx
    exact h t ht hne

end Gruppen2048.PC
