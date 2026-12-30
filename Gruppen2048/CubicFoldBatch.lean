module

public import Gruppen2048.CubicFoldRange
public import Gruppen2048.CubicFoldSwap
public import Gruppen2048.CubicFoldDimension
public import Gruppen2048.CubicFoldExact

/-! Eine lineare Familie von Tensoren lässt sich ohne Schleife über
alle ihre Elemente zählen. Bei fester Hilfsabbildung a ist die gemeinsame
Bedingung wieder linear. Wir beweisen alle Divisionen als Produktgleichungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    [Module.Finite F V] [Module.Finite F U] {k : ℕ}

noncomputable def piece (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) (a : Vec k →ₗ[F] U) : ℕ :=
  2 ^ ((k+1) * Module.finrank F V + Module.finrank F T -
    Module.finrank F (LinearMap.range (right f N A x T a)))

theorem term_sum (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) [Fintype T] [Fintype (Vec k →ₗ[F] U)] :
    2 ^ (k * Module.finrank F U) * (∑ t : T, term f (LinearMap.range t.val) N A x) =
      ∑ a : Vec k →ₗ[F] U, piece f N A x T a := by
  have key (t : T) : 2 ^ (k * Module.finrank F U) * term f (LinearMap.range t.val) N A x =
      2 ^ (Module.finrank F V - Module.finrank F N) *
        Nat.card (LinearMap.ker (left f N A x t.val)) := by
    have e := left_dim f N A x t.val
    rw [left_range] at e
    exact e
  rw [Finset.mul_sum]
  simp only [key]
  rw [← Finset.mul_sum,switch_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => right_dim f N A x T a

noncomputable def batch (f : V →ₗ[F] V) (N : Submodule F V) (T : Submodule F (U →ₗ[F] V))
    (A : First k) [Fintype (Vec k →ₗ[F] U)] : ℕ :=
  ∑ x : Vec k, ∑ a : Vec k →ₗ[F] U, piece f N A x T a

theorem weight_sum (f : V →ₗ[F] V) (N : Submodule F V) (T : Submodule F (U →ₗ[F] V))
    (hi : ∀ t : T, Stable f (LinearMap.range t.val))
    (hn : ∀ t : T, LinearMap.range t.val ≤ N)
    (A : First k) [Fintype T] [Fintype (Vec k →ₗ[F] U)] :
    (2 ^ (k * Module.finrank F U) * 2^k) *
        (∑ t : T, weight f (LinearMap.range t.val) (hi t) N.dualAnnihilator A ⊥) =
      batch f N T A := by
  rw [mul_assoc,mul_comm (2^k),Finset.sum_mul]
  simp only [fun t : T => weight_mul f (LinearMap.range t.val) N (hi t) (hn t) A]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => term_sum f N A x T

noncomputable def weighted (f : V →ₗ[F] V) (N : Submodule F V) (T : Submodule F (U →ₗ[F] V))
    (xs : List (First k × ℕ)) [Fintype (Vec k →ₗ[F] U)] : ℕ :=
  (xs.map (fun x => x.2 * batch f N T x.1)).sum

theorem whole_sum (f : V →ₗ[F] V) (N : Submodule F V) (T : Submodule F (U →ₗ[F] V))
    (hi : ∀ t : T, Stable f (LinearMap.range t.val))
    (hn : ∀ t : T, LinearMap.range t.val ≤ N)
    (xs : List (First k × ℕ)) [Fintype T] [Fintype (Vec k →ₗ[F] U)] :
    (2 ^ (k * Module.finrank F U) * 2^k) *
        (∑ t : T, whole f (LinearMap.range t.val) (hi t) N.dualAnnihilator xs) =
      weighted f N T xs := by
  induction xs with
  | nil => simp [whole,weighted]
  | cons a xs ih =>
    simp only [whole,weighted,List.map_cons,List.sum_cons,Finset.sum_add_distrib,
      ← Finset.mul_sum,mul_add] at ih ⊢
    rw [ih,mul_left_comm,weight_sum f N T hi hn]

theorem total_sum (f : V →ₗ[F] V) (hf : Function.Injective f) (N : Submodule F V)
    (T : Submodule F (U →ₗ[F] V)) (hi : ∀ t : T, Stable f (LinearMap.range t.val))
    (hn : ∀ t : T, LinearMap.range t.val ≤ N)
    (hk : ∀ y : N.dualAnnihilator, Stable f (LinearMap.ker y.val))
    (h0 : k ≠ 0) (h5 : k ≤ 5) [Fintype T] [Fintype (Vec k →ₗ[F] U)] :
    (2 ^ (k * Module.finrank F U) * 2^k) *
        ((∑ t : T, total f (LinearMap.range t.val) (hi t) N.dualAnnihilator k) * frames k k) =
      weighted f N T (smallReps k) := by
  have h (t : T) (y : N.dualAnnihilator) : LinearMap.range t.val ≤ LinearMap.ker y.val := by
    intro w hw
    have hy := y.property
    rw [Submodule.mem_dualAnnihilator] at hy
    exact LinearMap.mem_ker.mpr (hy w (hn t hw))
  rw [Finset.sum_mul]
  simp only [fun t : T => total_mul f hf (LinearMap.range t.val) (hi t)
    N.dualAnnihilator (h t) hk h0 h5]
  exact whole_sum f N T hi hn _

end Gruppen2048.Binary.Third.Pairing.Fold
