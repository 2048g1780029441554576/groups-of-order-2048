module

public import Gruppen2048.CubicAtMost

/-!
# Zählung aller Verkettungsabbildungen

Statt nur der injektiven Abbildungen werden hier alle linearen Abbildungen
`X : Vec k → V` mit `f ∘ X = X ∘ A` betrachtet. Ihre Anzahl hängt nur von der
Konjugationsklasse von `A` ab und ist die Zweierpotenz zur Dimension des
Lösungsraums. Damit wird die Gesamtzahl aller Paare `(A, X)` zu einer
gewichteten Summe über Vertreter der Konjugationsklassen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

section Allgemein

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-- Vorschalten eines Isomorphismus `s`, der `A` in `B` überführt,
auf dem Raum aller Verkettungsabbildungen. -/
noncomputable def allRepsTransport (f : V →ₗ[F] V) (A B s : First k)
    (h : ∀ x, B (s x) = s (A x)) : homs f A ≃ homs f B where
  toFun X := ⟨X.val.comp s.symm.toLinearMap, by
    refine (mem_homs f B _).mpr ?_
    intro x
    change f (X.val (s.symm x)) = X.val (s.symm (B x))
    have hx : s.symm (B x) = A (s.symm x) := by
      have hs := h (s.symm x)
      rw [LinearEquiv.apply_symm_apply] at hs
      rw [hs, LinearEquiv.symm_apply_apply]
    rw [hx]
    exact (mem_homs f A X.val).mp X.property (s.symm x)⟩
  invFun Y := ⟨Y.val.comp s.toLinearMap, by
    refine (mem_homs f A _).mpr ?_
    intro x
    change f (Y.val (s x)) = Y.val (s (A x))
    rw [← h x]
    exact (mem_homs f B Y.val).mp Y.property (s x)⟩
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

/-- Die Anzahl aller Verkettungsabbildungen hängt nur von der
Konjugationsklasse von `A` ab. -/
theorem homs_conj (f : V →ₗ[F] V) (A B : First k) (h : IsConj A B) :
    Nat.card (homs f A) = Nat.card (homs f B) := by
  obtain ⟨s, hs⟩ := isConj_iff.mp h
  have hm : B * s = s * A := by
    rw [← hs, inv_mul_cancel_right]
  have hx : ∀ x, B (s x) = s (A x) := by
    intro x
    exact DFunLike.congr_fun hm x
  exact Nat.card_congr (allRepsTransport f A B s hx)

/-- Die Bedingung, auf dem Nullraum zu verschwinden, ist leer: Der zugehörige
Unterraum umfasst alle Verkettungsabbildungen. -/
def vanishBotEquiv (f : V →ₗ[F] V) (A : First k) :
    vanish f A ⊥ ≃ homs f A where
  toFun X := X.val
  invFun X := ⟨X, show (⊥ : KernelSpace k) ≤ LinearMap.ker X.val from bot_le⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Gewichtete Summe über Klassenvertreter `x.1` mit Klassengrößen `x.2`. -/
noncomputable def homSum (f : V →ₗ[F] V) (xs : List (First k × ℕ)) : ℕ :=
  (xs.map (fun x => x.2 * 2 ^ nullity f x.1 ⊥)).sum

end Allgemein

section Endlich

/-- Die lineare Gruppe `First k` ist endlich. -/
theorem allReps_first_finite (k : ℕ) : Finite (First k) := by
  refine Finite.of_injective
    (fun A : First k => (fun x : Vec k => A x)) ?_
  intro A B h
  exact LinearEquiv.ext fun x => congrFun h x

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

/-- Die Anzahl aller Verkettungsabbildungen, ausgedrückt durch die Dimension
des Lösungsraums ohne Kernbedingung. -/
theorem homs_card_nullity (f : V →ₗ[F] V) (A : First k) :
    Nat.card (homs f A) = 2 ^ nullity f A ⊥ :=
  (Nat.card_congr (vanishBotEquiv f A)).symm.trans (vanish_card f A ⊥)

/-- Die Paare `(A, X)` werden faserweise über `A` gezählt. -/
theorem intertwiners_card_sum (f : V →ₗ[F] V) (k : ℕ) [Fintype (First k)] :
    Nat.card (Intertwiners f k) = ∑ A : First k, Nat.card (homs f A) := by
  classical
  let : ∀ A : First k, Fintype (homs f A) := fun _ => Fintype.ofFinite _
  change Nat.card (Σ A : First k, ↥(homs f A)) = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- Die gewichtete Summe über eine Klassenliste zählt genau alle Paare aus
einem Automorphismus `A` und einer Verkettungsabbildung zu `A`. -/
theorem homSum_eq (f : V →ₗ[F] V) {xs : List (First k × ℕ)}
    (hx : ClassList xs) :
    homSum f xs = Nat.card (Intertwiners f k) := by
  classical
  have : Finite (First k) := allReps_first_finite k
  let : Fintype (First k) := Fintype.ofFinite _
  calc
    homSum f xs
        = (xs.map (fun x => x.2 * Nat.card (homs f x.1))).sum := by
          unfold homSum
          simp only [homs_card_nullity]
    _ = ∑ A : First k, Nat.card (homs f A) :=
          (hx.sum_eq (fun A : First k => Nat.card (homs f A))
            (homs_conj f)).symm
    _ = Nat.card (Intertwiners f k) := (intertwiners_card_sum f k).symm

end Endlich

end Gruppen2048.Binary.Third.Interval
