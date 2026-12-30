module

public import Gruppen2048.PcSpaceTuple
public import Gruppen2048.PcSpaceCoords
public import Gruppen2048.PcSpaceProducts
public import Gruppen2048.PcSpaceCycl
import Mathlib.Tactic.FinCases

/-! Sämtliche zehn Basiswechsel in Dimension eins, zwei und drei. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

theorem eval_singles_id (g : BasisChange d) :
    contribution g (decode 1 [1]) = solutions g [true] := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 1 [1])).2.2
  have e0 : decode 1 [1] (unit 0) = ![1] := by
    rw [he]
    funext j
    fin_cases j; rfl
  rw [contribution_coords]
  refine Eq.trans ?_ ((single_card (fun x => g x = x)).trans (singles_id g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, e0]

theorem eval_pairs_id (g : BasisChange d) :
    contribution g (decode 2 [1,2]) = solutions g [true] * solutions g [true] := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 2 [1,2])).2.2
  have e0 : decode 2 [1,2] (unit 0) = ![1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 2 [1,2] (unit 1) = ![0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  rw [contribution_coords]
  refine Eq.trans ?_ ((pair_card (fun x y => g x = x ∧ g y = y)).trans (pairs_id g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1]

theorem eval_pairs_swap (g : BasisChange d) :
    contribution g (decode 2 [2,1]) = solutions g [true,false] := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 2 [2,1])).2.2
  have e0 : decode 2 [2,1] (unit 0) = ![0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 2 [2,1] (unit 1) = ![1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  rw [contribution_coords]
  refine Eq.trans ?_ ((pair_card (fun x y => g x = y ∧ g y = x)).trans (pairs_swap g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1]

theorem eval_pairs_cycle (g : BasisChange d) :
    contribution g (decode 2 [2,3]) = solutions g [true,true] := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 2 [2,3])).2.2
  have e0 : decode 2 [2,3] (unit 0) = ![0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 2 [2,3] (unit 1) = ![1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  rw [contribution_coords]
  refine Eq.trans ?_ ((pair_card (fun x y => g x = y ∧ g y = x + y)).trans (pairs_cycle g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1]

theorem eval_triples_id (g : BasisChange d) :
    contribution g (decode 3 [1,2,4]) = solutions g [true] ^ 3 := by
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
  rw [contribution_coords]
  refine Eq.trans ?_ ((triple_card (fun x y z => g x = x ∧ g y = y ∧ g z = z)).trans (triples_id g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

theorem eval_triples_cycle (g : BasisChange d) :
    contribution g (decode 3 [1,4,6]) = solutions g [true] * solutions g [true,true] := by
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
  rw [contribution_coords]
  refine Eq.trans ?_ ((triple_card (fun x y z => g x = x ∧ g y = z ∧ g z = y + z)).trans (triples_cycle g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

theorem eval_triples_swap (g : BasisChange d) :
    contribution g (decode 3 [2,1,4]) = solutions g [true,false] * solutions g [true] := by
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
  rw [contribution_coords]
  refine Eq.trans ?_ ((triple_card (fun x y z => g x = y ∧ g y = x ∧ g z = z)).trans (triples_swap g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

theorem eval_triples_seven (g : BasisChange d) :
    contribution g (decode 3 [2,4,7]) = solutions g [true,true,true] := by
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
  rw [contribution_coords]
  refine Eq.trans ?_ ((triple_card (fun x y z => g x = y ∧ g y = z ∧ g z = x + y + z)).trans (triples_seven g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, add_assoc]

theorem eval_triples_three (g : BasisChange d) :
    contribution g (decode 3 [2,4,3]) = solutions g [true,true,false] := by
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
  rw [contribution_coords]
  refine Eq.trans ?_ ((triple_card (fun x y z => g x = y ∧ g y = z ∧ g z = x + y)).trans (triples_three g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

theorem eval_triples_five (g : BasisChange d) :
    contribution g (decode 3 [2,4,5]) = solutions g [true,false,true] := by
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
  rw [contribution_coords]
  refine Eq.trans ?_ ((triple_card (fun x y z => g x = y ∧ g y = z ∧ g z = x + z)).trans (triples_five g))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2]

end Gruppen2048.Binary.Space
