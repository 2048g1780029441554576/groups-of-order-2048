module

public import Gruppen2048.CubicPairingDescend
public import Gruppen2048.CubicKernelAggregate
public import Gruppen2048.CubicPairingSwap
public import Gruppen2048.CubicPairingRank

/-! Die Summe über alle Funktionale wird durch eine Summe über
die Vektoren des kleinen Quellraums ersetzt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

noncomputable def moment (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) : ℕ :=
  (2 ^ Module.finrank F H * ∑ x : Vec k, 2 ^ Module.finrank F (zeros H Y x)) / 2^k

theorem sum_tests (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) [Fintype Y] :
    (∑ y : Y, Nat.card (LinearMap.ker (test H y.val))) = moment H Y := by
  have : Module.Finite F (Vec k →ₗ[F] V) := finite_hom
  have h : (∑ y : Y, Nat.card (LinearMap.ker (test H y.val))) * 2^k =
      2 ^ Module.finrank F H * ∑ x : Vec k, 2 ^ Module.finrank F (zeros H Y x) := by
    rw [Finset.sum_mul,← test_swap_pow,← natCard_two_pow H,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => test_rank H y.val
  rw [moment,← h,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

noncomputable def weight (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (A : First k) (B : KernelSpace k) : ℕ :=
  moment (common (induced f I hi) A B) (descended I Y)

theorem weight_eq (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) (A : First k) (B : KernelSpace k)
    [Fintype Y] :
    (∑ y : Y, 2 ^ Gruppen2048.Binary.Third.Interval.nullity (sectionMap f I (LinearMap.ker y.val) hi (hk y)) A B) =
      weight f I hi Y A B := by
  let := Fintype.ofEquiv Y (descendEquiv I Y h)
  simp only [← vanish_card]
  exact (descend_sum f I hi Y h hk A B).trans (sum_tests _ _)

noncomputable def monoMoment (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (A : First k) : ℕ :=
  subtractKer (weight f I hi Y A) (k+1) ⊥

theorem sum_monos (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (Y : Submodule F (Module.Dual F V)) (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val)) (A : First k) [Fintype Y] :
    (∑ y : Y, Nat.card (Monos (sectionMap f I (LinearMap.ker y.val) hi (hk y)) A)) =
      monoMoment f I hi Y A := by
  rw [aggregate_monos (V := fun y : Y => SectionSpace I (LinearMap.ker y.val))
      (fun y => sectionMap f I (LinearMap.ker y.val) hi (hk y)) A,monoMoment]
  exact congrArg (fun w => subtractKer w (k+1) ⊥) (funext fun B => weight_eq f I hi Y h hk A B)

end Gruppen2048.Binary.Third.Pairing
