module

public import Gruppen2048.CubicAllCount

/-! Eine Summe über Klassen der linearen Gruppe erfasst die Bilder bis
zu einer vorgegebenen Dimension. Der zweite Term der Differenz für
Dimension eins hat pro Funktional genau ein Bild, den Nullraum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

noncomputable def whole (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (xs : List (First k × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * weight f I hi Y x.1 ⊥)).sum

theorem whole_eq (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) [Fintype Y]
    (xs : List (First k × ℕ)) :
    whole f I hi Y xs =
      ∑ y : Y, homSum (sectionMap f I (LinearMap.ker y.val) hi (hk y)) xs := by
  induction xs with
  | nil => simp [whole,homSum]
  | cons x xs ih =>
    unfold whole homSum at *
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,← Finset.mul_sum,
      weight_eq f I hi Y h hk,ih]

noncomputable def total (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (k : ℕ) : ℕ :=
  if k = 0 then 2 ^ Module.finrank F Y
  else whole f I hi Y (smallReps k) / frames k k

theorem total_eq (f : V →ₗ[F] V) (hf : Function.Injective f)
    (I : Submodule F V) (hi : Stable f I) (Y : Submodule F (Module.Dual F V))
    (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) [Fintype Y]
    (n : ℕ) (hn : n ≤ 5) :
    total f I hi Y n =
      ∑ y : Y, Nat.card (AtMost (sectionMap f I (LinearMap.ker y.val) hi (hk y)) n) := by
  unfold total
  split
  next hz =>
    subst n
    simp only [atMost_zero,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    rw [← Nat.card_eq_fintype_card,card_eq_two_pow_finrank]
  next hz =>
    have pos : 0 < frames n n := by
      let := finite_basis n
      rw [← basis_count]
      exact Nat.card_pos
    rw [whole_eq f I hi Y h hk]
    simp only [fun y : Y => all_weighted _ (section_inj f hf I _ hi (hk y)) (smallReps_ok hz hn),
      ← Finset.sum_mul,Nat.mul_div_cancel _ pos]

theorem total_diff (f : V →ₗ[F] V) (hf : Function.Injective f)
    (I : Submodule F V) (hi : Stable f I) (Y : Submodule F (Module.Dual F V))
    (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) [Fintype Y]
    (n : ℕ) (hn : n+1 ≤ 5) :
    total f I hi Y (n+1) - total f I hi Y n =
      ∑ y : Y, Nat.card (Planes (sectionMap f I (LinearMap.ker y.val) hi (hk y)) (n+1)) := by
  rw [total_eq f hf I hi Y h hk _ hn,total_eq f hf I hi Y h hk n (by omega)]
  simp only [atMost_succ,Finset.sum_add_distrib,Nat.add_sub_cancel_left]

end Gruppen2048.Binary.Third.Pairing
