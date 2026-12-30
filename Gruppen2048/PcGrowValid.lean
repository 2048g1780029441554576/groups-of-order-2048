module

public import Gruppen2048.PcGrowFlag

/-!
# Korrektheit der Fahnenerweiterung

Wird eine gute Basis um eine Maske aus `growFlag` ergänzt, so entsteht
wieder eine gute Basis. Die neuen nichtleeren Teilsummen sind nämlich die
Maske selbst und ihre Summen mit den alten nichtleeren Teilsummen. Genau
deren Zulässigkeit prüft der Filter.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Eine nichtleere Teilsumme der erweiterten Liste ist entweder eine alte
nichtleere Teilsumme oder die Summe des neuen Vektors mit einer beliebigen
alten Teilsumme. Dies gilt auch für `x = 0`. -/
theorem mem_tail_combos_cons {a x : ℕ} {bs : List ℕ} :
    x ∈ (combos (a :: bs)).tail ↔
      x ∈ (combos bs).tail ∨ ∃ b ∈ combos bs, x = a ^^^ b := by
  -- Der Rest einer Verkettung, deren erster Teil nicht leer ist.
  have happ : ∀ l m : List ℕ, l ≠ [] → (l ++ m).tail = l.tail ++ m := by
    intro l m h
    cases l with
    | nil => exact absurd rfl h
    | cons y l => rfl
  have hne : combos bs ≠ [] := by
    intro h
    have h0 := combos_eq_zero_cons_tail bs
    exact List.cons_ne_nil _ _ (h0.symm.trans h)
  have he : (combos (a :: bs)).tail =
      (combos bs).tail ++ (combos bs).map (fun y => a ^^^ y) :=
    happ (combos bs) ((combos bs).map (fun y => a ^^^ y)) hne
  rw [he, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨y, hy, hxy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, hxy.symm⟩
  · rintro (h | ⟨y, hy, hxy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, hxy.symm⟩

/-- Im ersten Schritt ist die Filterbedingung leer. Jede zulässige Maske
liefert daher eine einelementige Fahne. -/
theorem growFlag_first (vs : List ℕ) :
    growFlag vs [] = vs.map (fun v => [v]) := by
  have h : (vs.filter fun x => (combos []).tail.all (fun a =>
      decide (x < (x ^^^ a)) && vs.contains (x ^^^ a))) = vs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  exact congrArg (List.map (fun v : ℕ => [v])) h

/-- Jede durch `growFlag` erzeugte Erweiterung einer guten Basis der
Länge `k` ist eine gute Basis der Länge `k + 1`. -/
theorem good_growFlag {k : ℕ} {vs bs cs : List ℕ}
    (hb : GoodBasis k vs bs) (hc : cs ∈ growFlag vs bs) :
    GoodBasis (k + 1) vs cs := by
  unfold growFlag at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hxv, hall⟩ := List.mem_filter.mp hx
  refine ⟨?_, ?_⟩
  · rw [List.length_cons, hb.1]
  · intro a ha
    rcases mem_tail_combos_cons.mp ha with h | ⟨b, hbm, rfl⟩
    · -- Alte Teilsummen sind nach Voraussetzung zulässig.
      exact hb.2 a h
    · rw [combos_eq_zero_cons_tail, List.mem_cons] at hbm
      rcases hbm with rfl | ht
      · -- Die leere alte Summe liefert die neue Maske selbst.
        rw [Nat.xor_zero]
        exact hxv
      · -- Alle übrigen Summen wurden durch den Filter geprüft.
        have h : (decide (x < (x ^^^ b)) && vs.contains (x ^^^ b)) = true :=
          List.all_eq_true.mp hall b ht
        rw [Bool.and_eq_true] at h
        simpa using h.2

end Gruppen2048.PC
