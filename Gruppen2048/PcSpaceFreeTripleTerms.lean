module

public import Gruppen2048.PcSpaceFreeTriple
import Mathlib.Tactic.FinCases

/-! Die freien Terme der sechs Basiswechsel in Dimension drei als Tripelanzahlen. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Drei Spalten sind genau dann unabhängig modulo `K`, wenn alle sieben
nichtleeren Summen den Unterraum `K` meiden. -/
theorem avoids_triple {d : ℕ} (K : Plane d) (v : Fin 3 → Vec d) :
    Avoids K (ofColumns v) ↔ FreeTriple K (v 0) (v 1) (v 2) := by
  have hn (i : Fin 3) : (unit i : Vec 3) ≠ 0 := by
    intro he
    have := congrFun he i
    simp [unit] at this
  unfold FreeTriple
  constructor
  · intro h
    -- Jede Summe von Spalten ist das Bild der entsprechenden Summe von Einheitsvektoren.
    have h01 : v 0 + v 1 ∉ K := by
      intro hh
      have he := h (unit 0 + unit 1) (by rwa [map_add, ofColumns_unit, ofColumns_unit])
      have := congrFun he 0
      simp [unit] at this
    have h02 : v 0 + v 2 ∉ K := by
      intro hh
      have he := h (unit 0 + unit 2) (by rwa [map_add, ofColumns_unit, ofColumns_unit])
      have := congrFun he 0
      simp [unit] at this
    have h12 : v 1 + v 2 ∉ K := by
      intro hh
      have he := h (unit 1 + unit 2) (by rwa [map_add, ofColumns_unit, ofColumns_unit])
      have := congrFun he 1
      simp [unit] at this
    have h012 : v 0 + v 1 + v 2 ∉ K := by
      intro hh
      have he := h (unit 0 + unit 1 + unit 2)
        (by rwa [map_add, map_add, ofColumns_unit, ofColumns_unit, ofColumns_unit])
      have := congrFun he 0
      simp [unit] at this
    exact ⟨⟨fun h0 => hn 0 (h _ (by rwa [ofColumns_unit])),
        fun h1 => hn 1 (h _ (by rwa [ofColumns_unit])), h01⟩,
      ⟨fun h2 => hn 2 (h _ (by rwa [ofColumns_unit])), h02, h12, h012⟩⟩
  · rintro ⟨⟨h0, h1, h01⟩, ⟨h2, h02, h12, h012⟩⟩ x hx
    have binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide
    rw [ofColumns_apply, Fin.sum_univ_three] at hx
    -- Fallunterscheidung nach den acht möglichen Koeffizientenvektoren.
    rcases binary (x 0) with e0 | e0 <;> rcases binary (x 1) with e1 | e1 <;>
      rcases binary (x 2) with e2 | e2 <;>
      simp only [e0, e1, e2, zero_smul, one_smul, zero_add, add_zero] at hx
    · funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
    · exact (h2 hx).elim
    · exact (h1 hx).elim
    · exact (h12 hx).elim
    · exact (h0 hx).elim
    · exact (h02 hx).elim
    · exact (h01 hx).elim
    · exact (h012 hx).elim

variable {d : ℕ}

/-- Allgemeine Reduktion: Ist das lineare System eines Basiswechsels der Dimension drei
durch `S` beschrieben, so zählt der freie Term die freien Tripel mit `S`. -/
private theorem freeTerm_triple_of_system (K : Plane d) (g : BasisChange d)
    (b : BasisChange 3) (S : Vec d → Vec d → Vec d → Prop)
    (hS : ∀ v : Fin 3 → Vec d,
      (∀ i, g (v i) = ∑ j, (b (unit i)) j • v j) ↔ S (v 0) (v 1) (v 2)) :
    freeTerm K g b = triples (fun x y z => FreeTriple K x y z ∧ S x y z) := by
  rw [freeTerm_coords]
  refine Eq.trans ?_ (triple_card (fun x y z => FreeTriple K x y z ∧ S x y z))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  -- Der erste Faktor ist die Unabhängigkeit, der zweite das lineare System.
  exact and_congr (avoids_triple K v) (hS v)

/-- Identität: Alle drei Spalten sind Fixpunkte und unabhängig modulo `K`. -/
theorem freeTerm_triple_id (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 3 [1,2,4]) =
      triples (fun x y z => FreeTriple K x y z ∧ g x = x ∧ g y = y ∧ g z = z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 3 [1,2,4])).2.2
  have e0 : decode 3 [1,2,4] (unit 0) = ![1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 3 [1,2,4] (unit 1) = ![0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 3 [1,2,4] (unit 2) = ![0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_triple_of_system K g _
    (fun x y z => g x = x ∧ g y = y ∧ g z = z) (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

/-- Fixpunkt und Dreierzyklus: `g` fixiert `x` und bildet `y` auf `z`, `z` auf `y + z` ab. -/
theorem freeTerm_triple_cycle (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 3 [1,4,6]) =
      triples (fun x y z => FreeTriple K x y z ∧ g x = x ∧ g y = z ∧ g z = y + z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 3 [1,4,6])).2.2
  have e0 : decode 3 [1,4,6] (unit 0) = ![1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 3 [1,4,6] (unit 1) = ![0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 3 [1,4,6] (unit 2) = ![0,1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_triple_of_system K g _
    (fun x y z => g x = x ∧ g y = z ∧ g z = y + z) (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

/-- Vertauschung: `g` tauscht `x` und `y` aus und fixiert `z`. -/
theorem freeTerm_triple_swap (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 3 [2,1,4]) =
      triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = x ∧ g z = z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 3 [2,1,4])).2.2
  have e0 : decode 3 [2,1,4] (unit 0) = ![0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 3 [2,1,4] (unit 1) = ![1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 3 [2,1,4] (unit 2) = ![0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_triple_of_system K g _
    (fun x y z => g x = y ∧ g y = x ∧ g z = z) (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

/-- Begleitmatrix mit letzter Spalte `7`: `g` bildet `z` auf `x + y + z` ab. -/
theorem freeTerm_triple_seven (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 3 [2,4,7]) =
      triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = z ∧ g z = x + y + z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 3 [2,4,7])).2.2
  have e0 : decode 3 [2,4,7] (unit 0) = ![0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 3 [2,4,7] (unit 1) = ![0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 3 [2,4,7] (unit 2) = ![1,1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_triple_of_system K g _
    (fun x y z => g x = y ∧ g y = z ∧ g z = x + y + z) (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, add_assoc]

/-- Begleitmatrix mit letzter Spalte `3`: `g` bildet `z` auf `x + y` ab. -/
theorem freeTerm_triple_three (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 3 [2,4,3]) =
      triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = z ∧ g z = x + y) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 3 [2,4,3])).2.2
  have e0 : decode 3 [2,4,3] (unit 0) = ![0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 3 [2,4,3] (unit 1) = ![0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 3 [2,4,3] (unit 2) = ![1,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_triple_of_system K g _
    (fun x y z => g x = y ∧ g y = z ∧ g z = x + y) (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

/-- Begleitmatrix mit letzter Spalte `5`: `g` bildet `z` auf `x + z` ab. -/
theorem freeTerm_triple_five (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 3 [2,4,5]) =
      triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = z ∧ g z = x + z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 3 [2,4,5])).2.2
  have e0 : decode 3 [2,4,5] (unit 0) = ![0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 3 [2,4,5] (unit 1) = ![0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 3 [2,4,5] (unit 2) = ![1,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_triple_of_system K g _
    (fun x y z => g x = y ∧ g y = z ∧ g z = x + z) (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

end Gruppen2048.Binary.Space
