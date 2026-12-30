module

public import Gruppen2048.CubicInterval
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Lineare Verkettungsabbildungen `Vec k → V` zwischen einem Automorphismus
der ersten Schicht und einem Endomorphismus von `V`: Anzahl aller Abbildungen,
Bilder der injektiven Abbildungen, Konjugationsinvarianz und Zerlegung
nach dem Kern. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

section Allgemein

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-- Der Unterraum der Abbildungen `X` mit `f ∘ X = X ∘ A`. -/
def homs (f : V →ₗ[F] V) (A : First k) : Submodule F (Vec k →ₗ[F] V) where
  carrier := {X | ∀ x, f (X x) = X (A x)}
  zero_mem' := by
    change ∀ x, f ((0 : Vec k →ₗ[F] V) x) = (0 : Vec k →ₗ[F] V) (A x)
    intro x
    simp only [LinearMap.zero_apply, map_zero]
  add_mem' := by
    intro X Y hX hY
    have hX' : ∀ x, f (X x) = X (A x) := hX
    have hY' : ∀ x, f (Y x) = Y (A x) := hY
    change ∀ x, f ((X + Y) x) = (X + Y) (A x)
    intro x
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hX' x, hY' x]
  smul_mem' := by
    intro c X hX
    have hX' : ∀ x, f (X x) = X (A x) := hX
    change ∀ x, f ((c • X) x) = (c • X) (A x)
    intro x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hX' x]

theorem mem_homs (f : V →ₗ[F] V) (A : First k) (X : Vec k →ₗ[F] V) :
    X ∈ homs f A ↔ ∀ x, f (X x) = X (A x) :=
  Iff.rfl

/-- Die injektiven Verkettungsabbildungen. -/
abbrev Monos (f : V →ₗ[F] V) (A : First k) :=
  {X : Vec k →ₗ[F] V // (∀ x, f (X x) = X (A x)) ∧ Function.Injective X}

/-- Das Bild einer injektiven Verkettungsabbildung ist stabil. -/
theorem monos_range_stable (f : V →ₗ[F] V) (A : First k) (X : Monos f A) :
    Stable f (LinearMap.range X.val) := by
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  exact LinearMap.mem_range.mpr ⟨A x, (X.prop.1 x).symm⟩

/-- Das Bild einer injektiven Verkettungsabbildung hat Dimension `k`. -/
theorem monos_range_finrank (f : V →ₗ[F] V) (A : First k) (X : Monos f A) :
    Module.finrank F (LinearMap.range X.val) = k := by
  have h : Module.finrank F (Vec k) = Module.finrank F (LinearMap.range X.val) :=
    (LinearEquiv.ofInjective X.val X.prop.2).finrank_eq
  have hk : Module.finrank F (Vec k) = k := by
    exact Module.finrank_fin_fun F
  exact h.symm.trans hk

/-- Jede injektive Verkettungsabbildung liefert einen stabilen Unterraum
der Dimension `k`. -/
noncomputable def monosRange (f : V →ₗ[F] V) (A : First k) (X : Monos f A) :
    Planes f k :=
  ⟨LinearMap.range X.val, monos_range_stable f A X, monos_range_finrank f A X⟩

/-- Vorschalten eines Isomorphismus `s`, der `A` in `B` überführt. -/
noncomputable def monosTransport (f : V →ₗ[F] V) (A B s : First k)
    (h : ∀ x, B (s x) = s (A x)) : Monos f A ≃ Monos f B where
  toFun X := ⟨X.val.comp s.symm.toLinearMap, by
    constructor
    · intro x
      change f (X.val (s.symm x)) = X.val (s.symm (B x))
      have hx : s.symm (B x) = A (s.symm x) := by
        have hs := h (s.symm x)
        rw [LinearEquiv.apply_symm_apply] at hs
        rw [hs, LinearEquiv.symm_apply_apply]
      rw [hx]
      exact X.prop.1 (s.symm x)
    · intro x y hxy
      change X.val (s.symm x) = X.val (s.symm y) at hxy
      exact s.symm.injective (X.prop.2 hxy)⟩
  invFun Y := ⟨Y.val.comp s.toLinearMap, by
    constructor
    · intro x
      change f (Y.val (s x)) = Y.val (s (A x))
      rw [← h x]
      exact Y.prop.1 (s x)
    · intro x y hxy
      change Y.val (s x) = Y.val (s y) at hxy
      exact s.injective (Y.prop.2 hxy)⟩
  left_inv X := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change X.val (s.symm (s x)) = X.val x
    rw [LinearEquiv.symm_apply_apply]
  right_inv Y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change Y.val (s (s.symm x)) = Y.val x
    rw [LinearEquiv.apply_symm_apply]

/-- Die Anzahl der injektiven Verkettungsabbildungen hängt nur von der
Konjugationsklasse von `A` ab. -/
theorem monos_conj (f : V →ₗ[F] V) (A B : First k) (h : IsConj A B) :
    Nat.card (Monos f A) = Nat.card (Monos f B) := by
  obtain ⟨s, hs⟩ := isConj_iff.mp h
  have hm : B * s = s * A := by
    rw [← hs, inv_mul_cancel_right]
  have hx : ∀ x, B (s x) = s (A x) := by
    intro x
    exact DFunLike.congr_fun hm x
  exact Nat.card_congr (monosTransport f A B s hx)

/-- Injektive Verkettungsabbildungen sind genau die Elemente von `homs f A`
mit trivialem Kern. -/
noncomputable def monosEquivKer (f : V →ₗ[F] V) (A : First k) :
    Monos f A ≃ {X : homs f A // LinearMap.ker X.val = ⊥} where
  toFun X :=
    ⟨⟨X.val, (mem_homs f A X.val).mpr X.prop.1⟩,
      LinearMap.ker_eq_bot.mpr X.prop.2⟩
  invFun Y :=
    ⟨Y.val.val, (mem_homs f A Y.val.val).mp Y.val.prop,
      LinearMap.ker_eq_bot.mp Y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Allgemein

section Endlich

/-- Ein endlich erzeugter Raum über `F` ist eine endliche Menge. -/
theorem finite_of_moduleFinite (W : Type) [AddCommGroup W] [Module F W]
    [Module.Finite F W] : Finite W := by
  exact Module.finite_of_finite F

/-- Ein Raum mit endlich vielen Elementen ist endlich erzeugt. -/
theorem moduleFinite_of_finite (W : Type) [AddCommGroup W] [Module F W]
    [Finite W] : Module.Finite F W := by
  infer_instance

/-- Mächtigkeit eines endlichen Raumes über `F`. -/
theorem card_eq_two_pow_finrank (W : Type) [AddCommGroup W] [Module F W]
    [Module.Finite F W] : Nat.card W = 2 ^ Module.finrank F W := by
  have h : Nat.card W = Nat.card (Fin (Module.finrank F W) → F) :=
    Nat.card_congr (Module.finBasis F W).equivFun.toEquiv
  rw [h]
  rw [Nat.card_eq_fintype_card]
  simp

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

instance homs_finite (f : V →ₗ[F] V) (A : First k) : Finite (homs f A) := by
  have : Finite V := finite_of_moduleFinite V
  refine Finite.of_injective
    (fun X : homs f A => (fun x : Vec k => X.val x)) ?_
  intro X Y h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact congrFun h x

instance monos_finite (f : V →ₗ[F] V) (A : First k) : Finite (Monos f A) :=
  Finite.of_equiv _ (monosEquivKer f A).symm

/-- Die Anzahl aller Verkettungsabbildungen ist eine Zweierpotenz. -/
theorem homs_card (f : V →ₗ[F] V) (A : First k) :
    Nat.card (homs f A) = 2 ^ Module.finrank F (homs f A) := by
  have : Module.Finite F (homs f A) := moduleFinite_of_finite (homs f A)
  exact card_eq_two_pow_finrank (homs f A)

/-- Zerlegung der Verkettungsabbildungen in injektive und nicht injektive. -/
theorem mono_decomp (f : V →ₗ[F] V) (A : First k) :
    Nat.card (homs f A) = Nat.card (Monos f A) +
      Nat.card {X : homs f A // LinearMap.ker X.val ≠ ⊥} := by
  classical
  calc
    Nat.card (homs f A)
        = Nat.card ({X : homs f A // LinearMap.ker X.val = ⊥} ⊕
            {X : homs f A // LinearMap.ker X.val ≠ ⊥}) :=
          Nat.card_congr
            (Equiv.sumCompl
              (fun X : homs f A => LinearMap.ker X.val = ⊥)).symm
    _ = Nat.card {X : homs f A // LinearMap.ker X.val = ⊥} +
          Nat.card {X : homs f A // LinearMap.ker X.val ≠ ⊥} :=
          Nat.card_sum
    _ = Nat.card (Monos f A) +
          Nat.card {X : homs f A // LinearMap.ker X.val ≠ ⊥} := by
          rw [Nat.card_congr (monosEquivKer f A)]

/-- Zählform der Zerlegung mit der Dimension des Verkettungsraumes. -/
theorem two_pow_finrank_homs (f : V →ₗ[F] V) (A : First k) :
    2 ^ Module.finrank F (homs f A) = Nat.card (Monos f A) +
      Nat.card {X : homs f A // LinearMap.ker X.val ≠ ⊥} :=
  (homs_card f A).symm.trans (mono_decomp f A)

end Endlich

end Gruppen2048.Binary.Third.Interval
