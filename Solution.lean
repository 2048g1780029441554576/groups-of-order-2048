module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Gruppen2048.FinalMeaning
public import Gruppen2048.Schluss

/-!
# The number of groups of order 2048

The statement is the one in `Challenge.lean`; the proof is `Gruppen2048.groups_2048`.
-/

public section

universe u

/-- Up to isomorphism there are exactly `1780029441554576` groups of order `2048 = 2 ^ 11`:
there is a family of that many groups of order 2048 which are pairwise non-isomorphic,
and every group of order 2048, in any universe, is isomorphic to a member of the family. -/
theorem groups_of_order_2048 :
    ∃ (G : Fin 1780029441554576 → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = 2048) ∧
      (∀ i j, Nonempty (G i ≃* G j) → i = j) ∧
      ∀ (H : Type u) [Group H], Nat.card H = 2048 → ∃ i, Nonempty (H ≃* G i) :=
  (Gruppen2048.numberOfGroups_eq_iff (by decide) _).mp Gruppen2048.groups_2048

#print axioms groups_of_order_2048
