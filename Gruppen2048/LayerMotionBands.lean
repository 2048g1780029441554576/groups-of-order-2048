module

public import Gruppen2048.LayerMotionFixed

/-! Kleine getrennte Kernelentscheidungen für Abschnitte einer Bitliste. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

variable {n : ℕ}

abbrev Slice (p : Bits n → Prop) (i a : ℕ) :=
  ∀ j : Fin a, p ⟨(i+j.val)%2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem join {p : Bits n → Prop} {i a b : ℕ} (u : Slice p i a) (v : Slice p (i+a) b) :
    Slice p i (a+b) := by
  intro j
  cases j using Fin.addCases with
  | left j => exact u j
  | right j => simpa only [Fin.val_natAdd,Nat.add_assoc] using v j

theorem cover {p : Bits n → Prop} (h : Slice p 0 (2^n)) : ∀ i, p i := by
  intro i
  simpa only [zero_add,Nat.mod_eq_of_lt i.isLt] using h i

#print axioms cover
#print axioms join

end Gruppen2048.Binary.Fourth.Layer.Fast
