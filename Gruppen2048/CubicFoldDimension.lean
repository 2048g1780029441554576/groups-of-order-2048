module

public import Gruppen2048.CubicFoldBase

/-! Kerngrößen der beiden gefalteten Abbildungen `left` und `right`.
Rangsatz und Dimensionsformeln liefern die Zweierpotenzen, mit denen die
Summen über `t` und über `a` ineinander umgerechnet werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    {k : ℕ}

/-- Dimension des Raums der linearen Abbildungen von `Vec m` nach `W`. -/
theorem fold_hom_dim (m : ℕ) (W : Type) [AddCommGroup W] [Module F W]
    [Module.Finite F W] :
    Module.finrank F (Vec m →ₗ[F] W) = m * Module.finrank F W := by
  rw [Module.finrank_linearMap, Interval.finrank_vec_frames]

/-- Dimension des Zielraums; der mittlere Faktor trägt nichts bei. -/
theorem output_dim (m : ℕ) (W : Type) [AddCommGroup W] [Module F W]
    [Module.Finite F W] :
    Module.finrank F (Output m W) = (m+1) * Module.finrank F W := by
  haveI i1 : Module.Finite F (Vec m →ₗ[F] W) := lift_finite_hom
  haveI i2 : Module.Finite F (Vec 0 →ₗ[F] W) := lift_finite_hom
  change Module.finrank F ((Vec m →ₗ[F] W) × (Vec 0 →ₗ[F] W) × W) = _
  rw [Module.finrank_prod, Module.finrank_prod, fold_hom_dim m W, fold_hom_dim 0 W,
    Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.one_mul]

variable [Module.Finite F V] [Module.Finite F U]

/-- Jeder Unterraum des Zielraums hat höchstens die Dimension `(k+1) * dim V`. -/
theorem output_sub_le (S : Submodule F (Output k V)) :
    Module.finrank F S ≤ (k+1) * Module.finrank F V := by
  haveI i1 : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  haveI i2 : Module.Finite F (Vec 0 →ₗ[F] V) := lift_finite_hom
  exact le_of_le_of_eq (Submodule.finrank_le S) (output_dim k V)

/-- Rangsatz für `left` mit ausgerechneter Dimension des Definitionsbereichs. -/
theorem left_rank_ker (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (t : U →ₗ[F] V) :
    Module.finrank F (LinearMap.range (left f N A x t)) +
        Module.finrank F (LinearMap.ker (left f N A x t)) =
      k * Module.finrank F V + (k * Module.finrank F U + Module.finrank F N) := by
  haveI i1 : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  haveI i2 : Module.Finite F (Vec k →ₗ[F] U) := lift_finite_hom
  have hd : Module.finrank F ((Vec k →ₗ[F] V) × (Vec k →ₗ[F] U) × N) =
      k * Module.finrank F V + (k * Module.finrank F U + Module.finrank F N) := by
    rw [Module.finrank_prod, Module.finrank_prod, fold_hom_dim k V, fold_hom_dim k U]
  exact (LinearMap.finrank_range_add_finrank_ker (left f N A x t)).trans hd

/-- Rangsatz für `right` mit ausgerechneter Dimension des Definitionsbereichs. -/
theorem right_rank_ker (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) (a : Vec k →ₗ[F] U) :
    Module.finrank F (LinearMap.range (right f N A x T a)) +
        Module.finrank F (LinearMap.ker (right f N A x T a)) =
      k * Module.finrank F V + (Module.finrank F T + Module.finrank F N) := by
  haveI i1 : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  have hd : Module.finrank F ((Vec k →ₗ[F] V) × T × N) =
      k * Module.finrank F V + (Module.finrank F T + Module.finrank F N) := by
    rw [Module.finrank_prod, Module.finrank_prod, fold_hom_dim k V]
  exact (LinearMap.finrank_range_add_finrank_ker (right f N A x T a)).trans hd

/-- Die Kerngröße von `left`, ausgedrückt durch den Rang von `left`. -/
theorem left_dim (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (t : U →ₗ[F] V) :
    (2:ℕ)^(k * Module.finrank F U) *
        (2:ℕ)^((k+1) * Module.finrank F V -
          Module.finrank F (LinearMap.range (left f N A x t))) =
      (2:ℕ)^(Module.finrank F V - Module.finrank F N) *
        Nat.card (LinearMap.ker (left f N A x t)) := by
  haveI i1 : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  haveI i2 : Module.Finite F (Vec k →ₗ[F] U) := lift_finite_hom
  have hc : Nat.card (LinearMap.ker (left f N A x t)) =
      (2:ℕ)^(Module.finrank F (LinearMap.ker (left f N A x t))) :=
    Interval.card_eq_two_pow_finrank _
  have hr := left_rank_ker f N A x t
  have ho : Module.finrank F (LinearMap.range (left f N A x t)) ≤
      (k+1) * Module.finrank F V := output_sub_le _
  have hn : Module.finrank F N ≤ Module.finrank F V := Submodule.finrank_le N
  have hk : (k+1) * Module.finrank F V =
      k * Module.finrank F V + Module.finrank F V := by
    rw [Nat.add_mul, Nat.one_mul]
  -- Vergleich der Exponenten
  have he : k * Module.finrank F U + ((k+1) * Module.finrank F V -
        Module.finrank F (LinearMap.range (left f N A x t))) =
      (Module.finrank F V - Module.finrank F N) +
        Module.finrank F (LinearMap.ker (left f N A x t)) := by
    rw [hk] at ho ⊢
    omega
  rw [hc, ← pow_add, ← pow_add, he]

/-- Die Kerngröße von `right`, ausgedrückt durch den Rang von `right`. -/
theorem right_dim (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) (a : Vec k →ₗ[F] U) [Finite T] :
    (2:ℕ)^(Module.finrank F V - Module.finrank F N) *
        Nat.card (LinearMap.ker (right f N A x T a)) =
      (2:ℕ)^((k+1) * Module.finrank F V + Module.finrank F T -
        Module.finrank F (LinearMap.range (right f N A x T a))) := by
  haveI i1 : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  have hT : Module.Finite F T := inferInstance
  have hc : Nat.card (LinearMap.ker (right f N A x T a)) =
      (2:ℕ)^(Module.finrank F (LinearMap.ker (right f N A x T a))) :=
    Interval.card_eq_two_pow_finrank (LinearMap.ker (right f N A x T a))
  have hr := right_rank_ker f N A x T a
  have hn : Module.finrank F N ≤ Module.finrank F V := Submodule.finrank_le N
  have hk : (k+1) * Module.finrank F V =
      k * Module.finrank F V + Module.finrank F V := by
    rw [Nat.add_mul, Nat.one_mul]
  -- Vergleich der Exponenten
  have he : (Module.finrank F V - Module.finrank F N) +
        Module.finrank F (LinearMap.ker (right f N A x T a)) =
      (k+1) * Module.finrank F V + Module.finrank F T -
        Module.finrank F (LinearMap.range (right f N A x T a)) := by
    rw [hk]
    omega
  rw [hc, ← pow_add, he]

end Gruppen2048.Binary.Third.Pairing.Fold
