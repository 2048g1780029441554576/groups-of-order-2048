module

public import Gruppen2048.CubicPairing
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Vertauschen der Kerne einer Paarung

Für einen Raum `H` linearer Abbildungen und einen Raum `Y` von Funktionalen
werden die Paare `(y, x)` mit `y (X x) = 0` für alle `X` in `H` auf zwei Arten
gezählt: einmal über `y` gefasert und einmal über `x` gefasert. Die Fasern
über `x` sind Unterräume, ihre Kardinalitäten also Potenzen von zwei.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

/-- Die Kardinalität einer endlichen abhängigen Summe ist die Summe der
Kardinalitäten ihrer Fasern. -/
theorem card_sigma_sum {I : Type} [Fintype I] (T : I → Type) [∀ i, Finite (T i)] :
    Nat.card (Σ i : I, T i) = ∑ i : I, Nat.card (T i) := by
  -- Jede Faser erhält eine Aufzählung aus ihrer Endlichkeit.
  let : ∀ i : I, Fintype (T i) := fun _ => Fintype.ofFinite _
  calc
    Nat.card (Σ i : I, T i) = Fintype.card (Σ i : I, T i) :=
      Nat.card_eq_fintype_card
    _ = ∑ i : I, Fintype.card (T i) := by
      rw [Fintype.card_sigma]
    _ = ∑ i : I, Nat.card (T i) :=
      Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-- Ein Funktional liegt genau dann in `zeros H Y x`, wenn es in `Y` liegt und
auf allen Werten `X x` mit `X` in `H` verschwindet. -/
theorem mem_zeros (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) (x : Vec k) (y : Module.Dual F V) :
    y ∈ zeros H Y x ↔ y ∈ Y ∧ ∀ X : H, y (X.val x) = 0 := by
  unfold zeros
  rw [Submodule.mem_inf, Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨hY, hA⟩
    refine ⟨hY, fun X => ?_⟩
    have h : y (evalAt H x X) = 0 :=
      hA _ (LinearMap.mem_range_self (evalAt H x) X)
    exact h
  · rintro ⟨hY, hA⟩
    refine ⟨hY, ?_⟩
    rintro _ ⟨X, rfl⟩
    exact hA X

/-- Vertauschen der beiden Koordinaten: Paare aus einem Funktional `y` in `Y`
und einem Vektor `x` im gemeinsamen Kern entsprechen Paaren aus einem Vektor
`x` und einem Funktional in `zeros H Y x`. -/
def swapEquiv (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) :
    (Σ y : Y, {x : Vec k // ∀ X : H, y.val (X.val x) = 0}) ≃
      (Σ x : Vec k, ↥(zeros H Y x)) where
  toFun p :=
    ⟨p.2.val, ⟨p.1.val,
      (mem_zeros H Y p.2.val p.1.val).mpr ⟨p.1.property, p.2.property⟩⟩⟩
  invFun q :=
    ⟨⟨q.2.val, ((mem_zeros H Y q.1 q.2.val).mp q.2.property).1⟩,
      ⟨q.1, ((mem_zeros H Y q.1 q.2.val).mp q.2.property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ist `Y` endlich, so ist auch jeder Raum `zeros H Y x` endlich. -/
theorem zeros_finite (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) [Finite Y] (x : Vec k) :
    Finite (zeros H Y x) :=
  -- Die Inklusion nach `Y` ist injektiv.
  Finite.of_injective
    (fun y : zeros H Y x =>
      (⟨y.val, ((mem_zeros H Y x y.val).mp y.property).1⟩ : Y))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Y => z.val) h))

/-- Doppelte Abzählung: Die Summe der Kerngrößen über alle Funktionale in `Y`
ist die Summe der Größen von `zeros H Y x` über alle Vektoren `x`. -/
theorem test_swap (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) [Fintype Y] :
    (∑ y : Y, Nat.card {x : Vec k // ∀ X : H, y.val (X.val x) = 0}) =
      ∑ x : Vec k, Nat.card (zeros H Y x) := by
  have hfin : ∀ x : Vec k, Finite (zeros H Y x) := fun x => zeros_finite H Y x
  calc
    (∑ y : Y, Nat.card {x : Vec k // ∀ X : H, y.val (X.val x) = 0}) =
        Nat.card (Σ y : Y, {x : Vec k // ∀ X : H, y.val (X.val x) = 0}) :=
      (card_sigma_sum
        (fun y : Y => {x : Vec k // ∀ X : H, y.val (X.val x) = 0})).symm
    _ = Nat.card (Σ x : Vec k, ↥(zeros H Y x)) :=
      Nat.card_congr (swapEquiv H Y)
    _ = ∑ x : Vec k, Nat.card (zeros H Y x) :=
      card_sigma_sum (fun x : Vec k => ↥(zeros H Y x))

/-- Die Kardinalität von `zeros H Y x` ist die durch die Dimension bestimmte
Potenz von zwei. -/
theorem zeros_card [Module.Finite F V] (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) (x : Vec k) :
    Nat.card (zeros H Y x) = 2 ^ Module.finrank F (zeros H Y x) := by
  exact Gruppen2048.Binary.Third.Interval.card_eq_two_pow_finrank (zeros H Y x)

/-- Die doppelte Abzählung in Dimensionsform: Der duale Parameter ist
eliminiert, und es bleibt eine Summe von Zweierpotenzen über alle Vektoren. -/
theorem test_swap_pow [Module.Finite F V] (H : Submodule F (Vec k →ₗ[F] V))
    (Y : Submodule F (Module.Dual F V)) [Fintype Y] :
    (∑ y : Y, Nat.card {x : Vec k // ∀ X : H, y.val (X.val x) = 0}) =
      ∑ x : Vec k, 2 ^ Module.finrank F (zeros H Y x) :=
  (test_swap H Y).trans (Finset.sum_congr rfl fun x _ => zeros_card H Y x)

end Gruppen2048.Binary.Third.Pairing
