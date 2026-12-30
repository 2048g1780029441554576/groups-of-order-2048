module

public import Gruppen2048.CubicPlaneKeys
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite

/-! Summen über Fixpunkte mit zweidimensionalem Träger,
ausgedrückt durch ihre geordneten Beschreibungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

/-- Eine Summe entlang einer Abbildung ist die Summe über das Ziel,
gewichtet mit den Kardinalitäten der Fasern. -/
theorem sum_key_fibers {α β : Type*} [Fintype α] [Fintype β]
    (k : α → β) (f : β → ℕ) :
    (∑ a : α, f (k a)) = ∑ x : β, Nat.card {a : α // k a = x} * f x := by
  classical
  calc
    (∑ a : α, f (k a)) = ∑ a : α, ∑ x : β, (if k a = x then f x else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    _ = ∑ x : β, ∑ a : α, (if k a = x then f x else 0) := Finset.sum_comm
    _ = ∑ x : β, Nat.card {a : α // k a = x} * f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul]

/-- Reine Schlüssel haben sechs, gemischte Schlüssel zwei geordnete
Beschreibungen. Daraus folgt die gewichtete Summenformel. -/
theorem ordered_sum {d : ℕ} {P : First d}
    [Fintype (High P)] [Fintype (Pure P)] [Fintype (Mixed P)]
    (f : High P → ℕ)
    (six : ∀ a : Pure P, Nat.card {b : Pure P // b.key = a.key} = 6)
    (two : ∀ a : Mixed P, Nat.card {b : Mixed P // b.key = a.key} = 2)
    (disj : ∀ a : Pure P, ∀ b : Mixed P, a.key ≠ b.key)
    (cover : ∀ x : High P, (∃ a : Pure P, a.key = x) ∨ ∃ b : Mixed P, b.key = x) :
    6 * (∑ x : High P, f x) =
      (∑ a : Pure P, f a.key) + 3 * (∑ a : Mixed P, f a.key) := by
  have hp := sum_key_fibers (Pure.key (P := P)) f
  have hm := sum_key_fibers (Mixed.key (P := P)) f
  rw [hp, hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases cover x with ⟨a, ha⟩ | ⟨b, hb⟩
  · -- Reiner Fall: sechs reine und keine gemischten Beschreibungen.
    subst ha
    have h6 : Nat.card {c : Pure P // c.key = a.key} = 6 := six a
    have h0 : Nat.card {c : Mixed P // c.key = a.key} = 0 := by
      haveI : IsEmpty {c : Mixed P // c.key = a.key} :=
        ⟨fun c => disj a c.1 c.2.symm⟩
      exact Nat.card_of_isEmpty
    rw [h6, h0]
    omega
  · -- Gemischter Fall: keine reinen und zwei gemischte Beschreibungen.
    subst hb
    have h2 : Nat.card {c : Mixed P // c.key = b.key} = 2 := two b
    have h0 : Nat.card {c : Pure P // c.key = b.key} = 0 := by
      haveI : IsEmpty {c : Pure P // c.key = b.key} :=
        ⟨fun c => disj c.1 b c.2⟩
      exact Nat.card_of_isEmpty
    rw [h0, h2]
    omega

end Gruppen2048.Binary.Third.Plane
