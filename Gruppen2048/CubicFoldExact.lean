module

public import Gruppen2048.CubicFoldBase

/-! Die beiden Divisionen in der Fixpunktformel gehen ohne Rest auf.
Daher darf zuerst über eine Familie von Zeilenräumen summiert werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

theorem moment_mul (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) :
    moment H Y * 2^k = 2 ^ Module.finrank F H * ∑ x : Vec k, 2 ^ Module.finrank F (zeros H Y x) := by
  let := finite_of_moduleFinite Y
  let := Fintype.ofFinite Y
  have : Module.Finite F (Vec k →ₗ[F] V) := finite_hom
  rw [← sum_tests,Finset.sum_mul,← test_swap_pow,← natCard_two_pow H,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => test_rank H y.val

noncomputable def term (f : V →ₗ[F] V) (I N : Submodule F V) (A : First k) (x : Vec k) :=
  (2 : ℕ)^((k+1) * Module.finrank F V -
    Module.finrank F (rawSpace f I N A (0 : Vec 0 →ₗ[F] Vec k) x))

theorem weight_mul (f : V →ₗ[F] V) (I N : Submodule F V) (hi : Stable f I)
    (h : I ≤ N) (A : First k) :
    weight f I hi N.dualAnnihilator A ⊥ * 2^k = ∑ x : Vec k, term f I N A x := by
  have hz : LinearMap.range (0 : Vec 0 →ₗ[F] Vec k) = ⊥ := LinearMap.range_zero
  rw [← hz,weight,moment_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← pow_add,term]
  congr 1
  simpa only [zero_mul,add_zero] using
    raw_exp f I N hi h A (0 : Vec 0 →ₗ[F] Vec k) x

theorem total_mul (f : V →ₗ[F] V) (hf : Function.Injective f)
    (I : Submodule F V) (hi : Stable f I) (Y : Submodule F (Module.Dual F V))
    (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hk : ∀ y : Y, Stable f (LinearMap.ker y.val))
    (h0 : k ≠ 0) (hn : k ≤ 5) :
    total f I hi Y k * frames k k = whole f I hi Y (smallReps k) := by
  let := finite_of_moduleFinite Y
  let := Fintype.ofFinite Y
  rw [total_eq f hf I hi Y h hk k hn,whole_eq f I hi Y h hk]
  simp only [fun y : Y => all_weighted _ (section_inj f hf I _ hi (hk y)) (smallReps_ok h0 hn),
    ← Finset.sum_mul]

end Gruppen2048.Binary.Third.Pairing.Fold
