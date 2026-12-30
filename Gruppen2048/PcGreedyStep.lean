module

public import Gruppen2048.PcGreedyDefs

/-!
# Der gierige Schritt für kanonische Basen

Eine Basis `bs` sei Anfangsstück der kanonischen Basis eines Unterraums,
dessen von Null verschiedene Vektoren in der Liste `l` stehen. Der kleinste
Vektor `a` aus `l` außerhalb des Erzeugnisses von `bs` setzt die Basis fort.
Alle Summen `a ^^^ x` mit nichtleerem `x` liegen wieder in `l` und außerhalb
des alten Erzeugnisses, sind also größer als `a`. Daher akzeptiert der Filter
in `growGreedy` den Vektor `a`, und die Anfangsstückeigenschaft bleibt erhalten.

Die Hilfssätze über `combos` tragen das Präfix `greedy_` und benutzen nur
die Definition von `combos`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Rechenregeln für XOR -/

/-- Vertauschen der beiden linken Summanden. -/
theorem greedy_xor_swap (a x v : ℕ) : a ^^^ (x ^^^ v) = x ^^^ (a ^^^ v) := by
  rw [← Nat.xor_assoc a x v, Nat.xor_comm a x, Nat.xor_assoc x a v]

/-- Ein doppelt auftretender Summand hebt sich weg. -/
theorem greedy_xor_pair (a u v : ℕ) : (a ^^^ u) ^^^ (a ^^^ v) = u ^^^ v := by
  rw [Nat.xor_comm a u, Nat.xor_assoc u a (a ^^^ v), ← Nat.xor_assoc a a v,
    Nat.xor_self, Nat.zero_xor]

/-- Ändert die Addition von `x` den Wert `a` nicht, so ist `x` gleich Null. -/
theorem greedy_eq_zero_of_xor {a x : ℕ} (e : a = a ^^^ x) : x = 0 := by
  calc
    x = 0 ^^^ x := (Nat.zero_xor x).symm
    _ = (a ^^^ a) ^^^ x := by rw [Nat.xor_self]
    _ = a ^^^ (a ^^^ x) := Nat.xor_assoc a a x
    _ = a ^^^ a := by rw [← e]
    _ = 0 := Nat.xor_self a

/-! ## Struktur der Kombinationen -/

/-- Rekursionsgleichung der Kombinationenliste. -/
theorem greedy_combos_cons (a : ℕ) (as : List ℕ) :
    combos (a :: as) = combos as ++ (combos as).map (fun x => a ^^^ x) :=
  rfl

/-- Die Kombinationenliste beginnt mit der leeren Summe. -/
theorem greedy_combos_head (l : List ℕ) : ∃ ys : List ℕ, combos l = 0 :: ys := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨ys, h⟩ := ih
    refine ⟨ys ++ (combos as).map (fun x => a ^^^ x), ?_⟩
    rw [greedy_combos_cons, h, List.cons_append]

/-- Die Null ist stets eine Kombination. -/
theorem greedy_zero_mem (l : List ℕ) : 0 ∈ combos l := by
  obtain ⟨ys, h⟩ := greedy_combos_head l
  rw [h]
  exact List.mem_cons.mpr (Or.inl rfl)

/-- Jede Kombination ist Null oder steht im Rest der Liste. -/
theorem greedy_zero_or_tail {l : List ℕ} {x : ℕ} (hx : x ∈ combos l) :
    x = 0 ∨ x ∈ (combos l).tail := by
  obtain ⟨ys, h⟩ := greedy_combos_head l
  rw [h] at hx ⊢
  exact List.mem_cons.mp hx

/-- Elemente der Kombinationenliste nach Hinzunahme eines Erzeugers. -/
theorem greedy_mem_cons (a : ℕ) (as : List ℕ) (x : ℕ) :
    x ∈ combos (a :: as) ↔ x ∈ combos as ∨ ∃ y ∈ combos as, a ^^^ y = x := by
  rw [greedy_combos_cons, List.mem_append, List.mem_map]

/-- Rekursionsgleichung für die nichtleeren Kombinationen. -/
theorem greedy_tail_cons (a : ℕ) (as : List ℕ) :
    (combos (a :: as)).tail =
      (combos as).tail ++ (combos as).map (fun x => a ^^^ x) := by
  obtain ⟨ys, h⟩ := greedy_combos_head as
  rw [greedy_combos_cons, h, List.cons_append, List.tail_cons, List.tail_cons]

/-- Der neue Erzeuger liegt im neuen Erzeugnis. -/
theorem greedy_self_mem (a : ℕ) (as : List ℕ) : a ∈ combos (a :: as) :=
  (greedy_mem_cons a as a).mpr (Or.inr ⟨0, greedy_zero_mem as, Nat.xor_zero a⟩)

/-- Die Kombinationen sind unter XOR abgeschlossen. -/
theorem greedy_combos_xor {l : List ℕ} {x y : ℕ}
    (hx : x ∈ combos l) (hy : y ∈ combos l) : x ^^^ y ∈ combos l := by
  induction l generalizing x y with
  | nil =>
    have e : combos ([] : List ℕ) = [0] := rfl
    rw [e, List.mem_singleton] at hx hy ⊢
    rw [hx, hy, Nat.xor_self]
  | cons a l ih =>
    rw [greedy_mem_cons] at hx hy ⊢
    rcases hx with hx | ⟨u, hu, rfl⟩
    · rcases hy with hy | ⟨v, hv, rfl⟩
      · exact Or.inl (ih hx hy)
      · exact Or.inr ⟨x ^^^ v, ih hx hv, greedy_xor_swap a x v⟩
    · rcases hy with hy | ⟨v, hv, rfl⟩
      · exact Or.inr ⟨u ^^^ y, ih hu hy, (Nat.xor_assoc a u y).symm⟩
      · rw [greedy_xor_pair]
        exact Or.inl (ih hu hv)

/-- Die Nebenklasse eines Vektors außerhalb des Erzeugnisses
trifft das Erzeugnis nicht. -/
theorem greedy_coset_not_mem {bs : List ℕ} {a x : ℕ}
    (hf : a ∉ combos bs) (hx : x ∈ combos bs) : (a ^^^ x) ∉ combos bs := by
  intro hm
  apply hf
  have h := greedy_combos_xor hm hx
  rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h

/-! ## Der gierige Schritt -/

/-- Der kleinste Vektor außerhalb des bisherigen Erzeugnisses wird von
`growGreedy` angenommen, und die verlängerte Basis ist wieder ein
Anfangsstück der kanonischen Basis. -/
theorem prefix_next {l vs bs : List ℕ} (h : PrefixOfLines l bs) (hz : 0 ∉ l)
    (hx : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → (a ^^^ b) ∈ l) (hv : ∀ x ∈ l, x ∈ vs)
    (a : ℕ) (ha : a ∈ l) (hf : a ∉ combos bs)
    (hmin : ∀ x ∈ l, x ∉ combos bs → a ≤ x) :
    (a :: bs) ∈ growGreedy vs bs ∧ PrefixOfLines l (a :: bs) := by
  obtain ⟨hbs, hlt, hsp⟩ := h
  -- Die Summen aus `a` und nichtleeren Kombinationen liegen in `l`.
  have hline : ∀ x ∈ (combos bs).tail, (a ^^^ x) ∈ l := by
    intro x ht
    refine hx a ha x (hsp x ht) ?_
    intro e
    apply hf
    rw [e]
    exact List.mem_of_mem_tail ht
  -- Wegen der Minimalität von `a` sind diese Summen echt größer.
  have hgt : ∀ x ∈ (combos bs).tail, a < (a ^^^ x) := by
    intro x ht
    have hle : a ≤ (a ^^^ x) :=
      hmin _ (hline x ht) (greedy_coset_not_mem hf (List.mem_of_mem_tail ht))
    refine Nat.lt_of_le_of_ne hle ?_
    intro e
    have h0 : x = 0 := greedy_eq_zero_of_xor e
    have hxl : x ∈ l := hsp x ht
    rw [h0] at hxl
    exact hz hxl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Der Filter akzeptiert `a`.
    unfold growGreedy
    refine List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hv a ha, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun b hb => hlt b hb a ha hf, hgt⟩
  · -- Alle Basisvektoren liegen in `l`.
    intro c hc
    rcases List.mem_cons.mp hc with hca | hc
    · rw [hca]
      exact ha
    · exact hbs c hc
  · -- Alle Basisvektoren sind kleiner als jeder Vektor außerhalb.
    intro c hc b hbl hb
    have hout : b ∉ combos bs := fun hm =>
      hb ((greedy_mem_cons a bs b).mpr (Or.inl hm))
    rcases List.mem_cons.mp hc with hca | hc
    · rw [hca]
      refine Nat.lt_of_le_of_ne (hmin b hbl hout) ?_
      intro e
      apply hb
      rw [← e]
      exact greedy_self_mem a bs
    · exact hlt c hc b hbl hout
  · -- Alle nichtleeren Kombinationen liegen in `l`.
    intro x ht
    rw [greedy_tail_cons, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hsp x ht
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp ht
      have he' : a ^^^ y = x := he
      rw [← he']
      rcases greedy_zero_or_tail hy with h0 | hy
      · rw [h0, Nat.xor_zero]
        exact ha
      · exact hline y hy

end Gruppen2048.PC
