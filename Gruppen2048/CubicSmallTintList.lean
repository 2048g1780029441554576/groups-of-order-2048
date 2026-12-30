module

public import Gruppen2048.CubicSmallVerify

/-! Split a costly collision class at a row boundary. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Tint

open Pairing

variable {d n e : ℕ} {ps : Places} {L R : List Item} {x : Item}

theorem concat (h : L.all (check d n e ps) = true) (k : R.all (check d n e ps) = true) :
    (L ++ R).all (check d n e ps) = true := by
  rw [List.all_append,h,k]
  rfl

theorem prepend (h : L.all (separate d e ps x) = true)
    (k : L.Pairwise fun a b => separate d e ps a b = true) :
    (x::L).Pairwise fun a b => separate d e ps a b = true :=
  List.pairwise_cons.mpr ⟨List.all_eq_true.mp h,k⟩

end Gruppen2048.Binary.Third.Small.Tint
