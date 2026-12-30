module

public import Gruppen2048.CubicFoldBase

/-! Vertauschung der Summation: Die Summe der Kerngrößen von `left` über alle
`t` stimmt mit der Summe der Kerngrößen von `right` über alle `a` überein.
Beide Seiten zählen dieselben Tupel `(t, a, X, n)`, denn nach `switch` sind
die beiden Kernbedingungen identisch. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    {k : ℕ}

/-- Die Kernbedingungen von `left` und `right` stimmen nach Vertauschen von
`t` und `a` überein. -/
theorem mem_ker_switch (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) (t : T) (X : Vec k →ₗ[F] V)
    (a : Vec k →ₗ[F] U) (n : N) :
    (X, a, n) ∈ LinearMap.ker (left f N A x t.val) ↔
      (X, t, n) ∈ LinearMap.ker (right f N A x T a) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, switch f N A x T t X a n]

/-- Die Äquivalenz der disjunkten Vereinigungen aller Kerne, bei der `t` und `a`
ihre Rollen als Index und als Komponente tauschen. -/
noncomputable def switchEquiv (f : V →ₗ[F] V) (N : Submodule F V) (A : First k)
    (x : Vec k) (T : Submodule F (U →ₗ[F] V)) :
    (Σ t : T, LinearMap.ker (left f N A x t.val)) ≃
      (Σ a : Vec k →ₗ[F] U, LinearMap.ker (right f N A x T a)) where
  toFun p :=
    ⟨p.2.val.2.1, ⟨(p.2.val.1, p.1, p.2.val.2.2),
      (mem_ker_switch f N A x T p.1 p.2.val.1 p.2.val.2.1 p.2.val.2.2).mp p.2.property⟩⟩
  invFun q :=
    ⟨q.2.val.2.1, ⟨(q.2.val.1, q.1, q.2.val.2.2),
      (mem_ker_switch f N A x T q.2.val.2.1 q.2.val.1 q.1 q.2.val.2.2).mpr q.2.property⟩⟩
  left_inv := by
    rintro ⟨t, ⟨⟨X, a, n⟩, h⟩⟩
    rfl
  right_inv := by
    rintro ⟨a, ⟨⟨X, t, n⟩, h⟩⟩
    rfl

/-- Die Vertauschung der Summen, wenn nur die Endlichkeit der beteiligten
Mengen vorausgesetzt wird. -/
theorem switch_sum_of_finite (f : V →ₗ[F] V) (N : Submodule F V) (A : First k)
    (x : Vec k) (T : Submodule F (U →ₗ[F] V)) [Fintype T]
    [Fintype (Vec k →ₗ[F] U)] [Finite (Vec k →ₗ[F] V)] [Finite N] :
    (∑ t : T, Nat.card (LinearMap.ker (left f N A x t.val))) =
      ∑ a : Vec k →ₗ[F] U, Nat.card (LinearMap.ker (right f N A x T a)) := by
  -- Alle Kerne sind Teilmengen endlicher Produkte.
  haveI hl : ∀ t : T, Finite (LinearMap.ker (left f N A x t.val)) := fun t =>
    Finite.of_injective
      (fun z : LinearMap.ker (left f N A x t.val) => z.val) Subtype.val_injective
  haveI hr : ∀ a : Vec k →ₗ[F] U, Finite (LinearMap.ker (right f N A x T a)) := fun a =>
    Finite.of_injective
      (fun z : LinearMap.ker (right f N A x T a) => z.val) Subtype.val_injective
  -- Beide Summen sind Mächtigkeiten disjunkter Vereinigungen.
  have h1 : Nat.card (Σ t : T, LinearMap.ker (left f N A x t.val)) =
      ∑ t : T, Nat.card (LinearMap.ker (left f N A x t.val)) := Nat.card_sigma
  have h2 : Nat.card (Σ a : Vec k →ₗ[F] U, LinearMap.ker (right f N A x T a)) =
      ∑ a : Vec k →ₗ[F] U, Nat.card (LinearMap.ker (right f N A x T a)) := Nat.card_sigma
  exact h1.symm.trans ((Nat.card_congr (switchEquiv f N A x T)).trans h2)

/-- Die Summe über `t` darf durch die Summe über `a` ersetzt werden. -/
theorem switch_sum (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (T : Submodule F (U →ₗ[F] V)) [Fintype T] [Fintype (Vec k →ₗ[F] U)]
    [Module.Finite F V] [Module.Finite F U] :
    (∑ t : T, Nat.card (LinearMap.ker (left f N A x t.val))) =
      ∑ a : Vec k →ₗ[F] U, Nat.card (LinearMap.ker (right f N A x T a)) := by
  -- Endlichkeit von `V` und damit von `N`.
  haveI hV : Finite V := Interval.finite_of_moduleFinite V
  haveI hN : Finite N :=
    Finite.of_injective (fun n : N => n.val) Subtype.val_injective
  -- Endlichkeit des Raums der linearen Abbildungen nach `V`.
  haveI hM : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  haveI hH : Finite (Vec k →ₗ[F] V) :=
    Interval.finite_of_moduleFinite (Vec k →ₗ[F] V)
  exact switch_sum_of_finite f N A x T

end Gruppen2048.Binary.Third.Pairing.Fold
