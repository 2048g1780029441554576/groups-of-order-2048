module

public import Gruppen2048.CubicRestriction
public import Gruppen2048.CubicLineLaw
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Gruppen2048.CubicIntervalLinear

/-!
# Einschränkung auf einen Unterraum von Zielwerten

Eine skalarwertige quadratische Abbildung `diag a` lässt sich genau dann durch
eine lineare Abbildung mit Werten in einem Unterraum `L` von `Target d`
darstellen, wenn sie die passenden Verschwindungsbedingungen erfüllt. Hier wird
die Existenz der Darstellung bewiesen. Dazu wird `L` durch Koordinaten
beschrieben und das Einschränkungskriterium `restriction_iff` angewendet.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Die linearen Anteile der durch `E` parametrisierten Elemente von `L`. -/
def spanRestrictRow (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L) :
    Vec e →ₗ[F] Vec d →ₗ[F] F :=
  LinearMap.fst F (Covec d) F ∘ₗ L.subtype ∘ₗ E

/-- Die zu `E` gehörige bilineare Wirkung. -/
def spanRestrictAction (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L) :
    ActionData d e 1 :=
  LinearMap.mk₂ F (fun (x : Vec d) (w : Vec e) => fromField (spanRestrictRow L E w x))
    (fun x y w => by simp only [map_add])
    (fun c x w => by simp only [map_smul])
    (fun x v w => by simp only [map_add, LinearMap.add_apply])
    (fun c x w => by simp only [map_smul, LinearMap.smul_apply])

/-- Die skalaren Anteile der durch `E` parametrisierten Elemente von `L`. -/
def spanRestrictScalar (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L) :
    Vec e →ₗ[F] Vec 1 :=
  fromField ∘ₗ LinearMap.snd F (Covec d) F ∘ₗ L.subtype ∘ₗ E

/-- Ausgewertete Wirkung. -/
theorem spanRestrictAction_apply (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L)
    (x : Vec d) (w : Vec e) :
    spanRestrictAction L E x w = fromField ((E w).val.1 x) := rfl

/-- Ausgewerteter skalarer Anteil. -/
theorem spanRestrictScalar_apply (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L)
    (w : Vec e) :
    spanRestrictScalar L E w = fromField ((E w).val.2) := rfl

/-- Stimmt die Wirkung von `x` mit dem skalaren Anteil überein, so erfüllt `x`
alle affinen Gleichungen aus `L`. -/
theorem spanRestrict_affine (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L)
    (hE : Function.Surjective E) (x : Vec d)
    (hx : spanRestrictAction L E x = spanRestrictScalar L E) :
    ∀ p ∈ L, p.1 x = p.2 := by
  intro p hp
  obtain ⟨w, hw⟩ := hE ⟨p, hp⟩
  have hv : fromField ((E w).val.1 x) = fromField ((E w).val.2) :=
    LinearMap.congr_fun hx w
  rw [hw] at hv
  exact congrFun hv 0

/-- Verschwindet die Wirkung von `x`, so erfüllt `x` alle homogenen
Gleichungen aus `L`. -/
theorem spanRestrict_kernel (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L)
    (hE : Function.Surjective E) (x : Vec d)
    (hx : spanRestrictAction L E x = 0) :
    ∀ p ∈ L, p.1 x = 0 := by
  intro p hp
  obtain ⟨w, hw⟩ := hE ⟨p, hp⟩
  have hv : fromField ((E w).val.1 x) = 0 := LinearMap.congr_fun hx w
  rw [hw] at hv
  exact congrFun hv 0

/-- Die Darstellung für einen Unterraum mit gegebener linearer
Parametrisierung. -/
theorem spanRestrict_param (L : Submodule F (Target d)) (E : Vec e →ₗ[F] L)
    (hE : Function.Surjective E) (a : Coeffs d)
    (h : ∀ x : Vec d, (∀ p ∈ L, p.1 x = p.2) → diag a x = 0)
    (k : ∀ x y : Vec d, (∀ p ∈ L, p.1 x = 0) → (∀ p ∈ L, p.1 y = 0) →
      bil a x y + bil a y x = 0) :
    ∃ T : Vec d →ₗ[F] Target d,
      (∀ x, T x ∈ L) ∧ ∀ x, diag a x = fromField ((T x).1 x + (T x).2) := by
  have h1 : ∀ x : Vec d,
      spanRestrictAction L E x = spanRestrictScalar L E → diag a x = 0 :=
    fun x hx => h x (spanRestrict_affine L E hE x hx)
  have h2 : ∀ x y : Vec d, spanRestrictAction L E x = 0 →
      spanRestrictAction L E y = 0 → bil a x y + bil a y x = 0 :=
    fun x y hx hy =>
      k x y (spanRestrict_kernel L E hE x hx) (spanRestrict_kernel L E hE y hy)
  obtain ⟨T, hT⟩ :=
    (restriction_iff (spanRestrictAction L E) (spanRestrictScalar L E) a).mpr ⟨h1, h2⟩
  refine ⟨L.subtype ∘ₗ E ∘ₗ T, fun x => (E (T x)).property, fun x => ?_⟩
  -- Beide Summanden werden im Körper zusammengefasst.
  have hs : fromField ((E (T x)).val.1 x + (E (T x)).val.2) =
      fromField ((E (T x)).val.1 x) + fromField ((E (T x)).val.2) :=
    map_add fromField _ _
  exact (hT x).trans hs.symm

theorem span_basis (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Nonempty (Vec (Module.finrank F V) ≃ₗ[F] V) :=
  ⟨(Module.finBasis F V).equivFun.symm⟩

/-- Verschwindet `diag a` auf der affinen Lösungsmenge von `L` und die
Polarform auf der homogenen Lösungsmenge, so wird `diag a` durch eine lineare
Abbildung mit Werten in `L` dargestellt. -/
theorem span_restriction {d : ℕ} (L : Submodule F (Target d)) (a : Coeffs d)
    (h : ∀ x : Vec d, (∀ p ∈ L, p.1 x = p.2) → diag a x = 0)
    (k : ∀ x y : Vec d, (∀ p ∈ L, p.1 x = 0) → (∀ p ∈ L, p.1 y = 0) →
      bil a x y + bil a y x = 0) :
    ∃ T : Vec d →ₗ[F] Target d,
      (∀ x, T x ∈ L) ∧ ∀ x, diag a x = fromField ((T x).1 x + (T x).2) := by
  -- Koordinaten auf dem endlichdimensionalen Unterraum.
  obtain ⟨E⟩ := span_basis L
  exact spanRestrict_param L E.toLinearMap E.surjective a h k

end Gruppen2048.Binary.Third
