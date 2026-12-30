module

public import Gruppen2048.PcSpaceFreeCoords
public import Gruppen2048.PcSpacePair
public import Gruppen2048.PcSpaceSystems
import Mathlib.Tactic.FinCases

/-! Die freien Terme der drei Basiswechsel in Dimension zwei als Paaranzahlen. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-- Identität: Beide Spalten sind Fixpunkte und unabhängig modulo `K`. -/
theorem freeTerm_pair_id (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 2 [1,2]) =
      pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = x ∧ g y = y) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 2 [1,2])).2.2
  have e0 : decode 2 [1,2] (unit 0) = ![1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 2 [1,2] (unit 1) = ![0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  rw [freeTerm_coords]
  refine Eq.trans ?_ (pair_card (fun x y =>
    (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = x ∧ g y = y))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  -- Der erste Faktor ist die Unabhängigkeit, der zweite das lineare System.
  refine and_congr (avoids_pair K v) ?_
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1]

/-- Vertauschung: Die beiden Spalten werden durch `g` ausgetauscht. -/
theorem freeTerm_pair_swap (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 2 [2,1]) =
      pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 2 [2,1])).2.2
  have e0 : decode 2 [2,1] (unit 0) = ![0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 2 [2,1] (unit 1) = ![1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  rw [freeTerm_coords]
  refine Eq.trans ?_ (pair_card (fun x y =>
    (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  -- Der erste Faktor ist die Unabhängigkeit, der zweite das lineare System.
  refine and_congr (avoids_pair K v) ?_
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1]

/-- Dreierzyklus: `g` bildet `x` auf `y` und `y` auf `x + y` ab. -/
theorem freeTerm_pair_cycle (K : Plane d) (g : BasisChange d) :
    freeTerm K g (decode 2 [2,3]) =
      pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x + y) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 2 [2,3])).2.2
  have e0 : decode 2 [2,3] (unit 0) = ![0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 2 [2,3] (unit 1) = ![1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  rw [freeTerm_coords]
  refine Eq.trans ?_ (pair_card (fun x y =>
    (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x + y))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  -- Der erste Faktor ist die Unabhängigkeit, der zweite das lineare System.
  refine and_congr (avoids_pair K v) ?_
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1]

end Gruppen2048.Binary.Space
