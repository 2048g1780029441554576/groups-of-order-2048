module

public import Gruppen2048.PcSpaceSmall

/-!
# Paarsysteme zu kleinen Basiswechseln

Die Zahl der Paare, die ein kleines lineares System zu einem Basiswechsel `g`
erfüllen, wird auf die Kerngröße eines Polynoms in `g` zurückgeführt:

* `g x = x` gehört zu `1 + X`,
* `g x = y`, `g y = x` gehört zu `1 + X ^ 2`,
* `g x = y`, `g y = x + y` gehört zu `1 + X + X ^ 2`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-! ## Rechnen in Charakteristik zwei -/

/-- Jeder Vektor über `F` ist zu sich selbst invers. -/
private theorem pairAux_add_self (x : Vec d) : x + x = 0 := by
  have h : ∀ a : F, a + a = 0 := by decide
  funext i
  exact h (x i)

/-- Eine Summe verschwindet genau dann, wenn beide Summanden gleich sind. -/
private theorem pairAux_add_eq_zero (x y : Vec d) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (pairAux_add_self y).symm)
  · intro h
    subst h
    exact pairAux_add_self _

/-! ## Auswertung der drei Polynome -/

/-- Auswertung von `1 + X`. -/
private theorem pairAux_eval_id (g : BasisChange d) (x : Vec d) :
    probeFun g (coefficients [true]) x = x + g x := by
  simp [coefficients, probeFun]

/-- Auswertung von `1 + X ^ 2`. -/
private theorem pairAux_eval_swap (g : BasisChange d) (x : Vec d) :
    probeFun g (coefficients [true, false]) x = x + g (g x) := by
  simp [coefficients, probeFun]

/-- Auswertung von `1 + X + X ^ 2`. -/
private theorem pairAux_eval_cycle (g : BasisChange d) (x : Vec d) :
    probeFun g (coefficients [true, true]) x = x + (g x + g (g x)) := by
  simp [coefficients, probeFun, map_add]

/-! ## Gleichungen als Kernbedingungen -/

/-- Fixpunkte bilden den Kern von `1 + X`. -/
private theorem pairAux_iff_id (g : BasisChange d) (x : Vec d) :
    g x = x ↔ probeFun g (coefficients [true]) x = 0 := by
  rw [pairAux_eval_id, pairAux_add_eq_zero x (g x)]
  exact eq_comm

/-- Fixpunkte des Quadrats bilden den Kern von `1 + X ^ 2`. -/
private theorem pairAux_iff_swap (g : BasisChange d) (x : Vec d) :
    g (g x) = x ↔ probeFun g (coefficients [true, false]) x = 0 := by
  rw [pairAux_eval_swap, pairAux_add_eq_zero x (g (g x))]
  exact eq_comm

/-- Die Rekursion `g (g x) = x + g x` beschreibt den Kern von `1 + X + X ^ 2`. -/
private theorem pairAux_iff_cycle (g : BasisChange d) (x : Vec d) :
    g (g x) = x + g x ↔ probeFun g (coefficients [true, true]) x = 0 := by
  rw [pairAux_eval_cycle, ← add_assoc x (g x) (g (g x)),
    pairAux_add_eq_zero (x + g x) (g (g x))]
  exact eq_comm

/-! ## Zählformeln -/

/-- Die Fixpunkte von `g` werden durch den Kern von `1 + X` gezählt. -/
theorem singles_id (g : BasisChange d) :
    singles (fun x => g x = x) = solutions g [true] := by
  rw [solutions_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (pairAux_iff_id g))

/-- Paare von Fixpunkten: Die beiden Komponenten sind unabhängig wählbar. -/
theorem pairs_id (g : BasisChange d) :
    pairs (fun x y => g x = x ∧ g y = y) = solutions g [true] * solutions g [true] := by
  rw [← singles_id g]
  let e : {u : Vec d × Vec d // g u.1 = u.1 ∧ g u.2 = u.2} ≃
      {x : Vec d // g x = x} × {y : Vec d // g y = y} :=
    { toFun := fun u => (⟨u.1.1, u.2.1⟩, ⟨u.1.2, u.2.2⟩)
      invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- Von `g` vertauschte Paare: Die erste Komponente bestimmt die zweite. -/
theorem pairs_swap (g : BasisChange d) :
    pairs (fun x y => g x = y ∧ g y = x) = solutions g [true, false] := by
  rw [solutions_card]
  let e : {u : Vec d × Vec d // g u.1 = u.2 ∧ g u.2 = u.1} ≃
      {x : Vec d // g (g x) = x} :=
    { toFun := fun u =>
        ⟨u.1.1, (congrArg (fun z : Vec d => g z) u.2.1).trans u.2.2⟩
      invFun := fun x => ⟨(x.1, g x.1), rfl, x.2⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl u.2.1)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans
    (Nat.card_congr (Equiv.subtypeEquivRight (pairAux_iff_swap g)))

/-- Von `g` zyklisch bewegte Paare: Auch hier bestimmt die erste Komponente
die zweite. -/
theorem pairs_cycle (g : BasisChange d) :
    pairs (fun x y => g x = y ∧ g y = x + y) = solutions g [true, true] := by
  rw [solutions_card]
  let e : {u : Vec d × Vec d // g u.1 = u.2 ∧ g u.2 = u.1 + u.2} ≃
      {x : Vec d // g (g x) = x + g x} :=
    { toFun := fun u =>
        ⟨u.1.1, (congrArg (fun z : Vec d => g z) u.2.1).trans
          (u.2.2.trans (congrArg (fun z : Vec d => u.1.1 + z) u.2.1.symm))⟩
      invFun := fun x => ⟨(x.1, g x.1), rfl, x.2⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl u.2.1)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans
    (Nat.card_congr (Equiv.subtypeEquivRight (pairAux_iff_cycle g)))

end Gruppen2048.Binary.Space
