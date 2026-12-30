module

public import Gruppen2048.FlatWords

@[expose] public section

namespace Gruppen2048.Flat

open PC

variable {p : List ℕ} {a b c d : List Code} {e f : List BasisLabel}

theorem mergeSteps (h : Steps p a b) (h' : Steps p c d) : Steps p (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons h _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons h ih

theorem mergeBlocks (h : BasisBlocks p 1 a e) (h' : BasisBlocks p 1 c f) :
    BasisBlocks p 1 (a ++ c) (e ++ f) := by
  induction h with
  | nil => exact h'
  | cons h _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons h ih

end Gruppen2048.Flat
