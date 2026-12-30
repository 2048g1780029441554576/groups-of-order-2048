module

public import Gruppen2048.CubicAtMost
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Umrahmung linearer Abbildungen mit gleichem Bild

Zwei lineare Abbildungen `X` und `Y` mit derselben endlichdimensionalen Quelle
und demselben Bild unterscheiden sich nur um einen Automorphismus der Quelle.
Die Bahnen der linearen Gruppe `First k` auf den Abbildungen `Vec k → V`
entsprechen also genau den Bildern dieser Abbildungen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

/-- Jede lineare Abbildung über einem Körper besitzt eine lineare
Pseudoinverse: Man wählt einen Schnitt über dem Bild und setzt ihn fort. -/
theorem reframe_pseudoinverse {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (B : U →ₗ[K] W) :
    ∃ J : W →ₗ[K] U, ∀ u, B (J (B u)) = B u := by
  -- Die Einschränkung auf das Bild ist surjektiv.
  have hsurj : LinearMap.range B.rangeRestrict = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  -- Linearer Schnitt über dem Bild.
  obtain ⟨s, hs⟩ :=
    LinearMap.exists_rightInverse_of_surjective B.rangeRestrict hsurj
  -- Fortsetzung des Schnitts auf den ganzen Zielraum.
  obtain ⟨J, hJ⟩ := LinearMap.exists_extend s
  refine ⟨J, fun u => ?_⟩
  have h1 : J (B u) = s (B.rangeRestrict u) :=
    LinearMap.congr_fun hJ (B.rangeRestrict u)
  have h2 : B.rangeRestrict (s (B.rangeRestrict u)) = B.rangeRestrict u :=
    LinearMap.congr_fun hs (B.rangeRestrict u)
  have h3 := congrArg Subtype.val h2
  rw [h1]
  exact h3

/-- Bei gleichem Bild sind die Kerne isomorph. Dies folgt aus dem Rangsatz. -/
theorem reframe_ker_equiv {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W]
    (X Y : U →ₗ[K] W) (hr : LinearMap.range X = LinearMap.range Y) :
    Nonempty (LinearMap.ker Y ≃ₗ[K] LinearMap.ker X) := by
  have hx := LinearMap.finrank_range_add_finrank_ker X
  have hy := LinearMap.finrank_range_add_finrank_ker Y
  rw [hr] at hx
  have hk : Module.finrank K (LinearMap.ker Y) =
      Module.finrank K (LinearMap.ker X) := by
    omega
  exact ⟨LinearEquiv.ofFinrankEq _ _ hk⟩

/-- Allgemeine Fassung über einem beliebigen Körper: Haben `X` und `Y`
dasselbe Bild, so geht `Y` aus `X` durch einen Automorphismus der
endlichdimensionalen Quelle hervor. -/
theorem reframe_general {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W]
    (X Y : U →ₗ[K] W) (hr : LinearMap.range X = LinearMap.range Y) :
    ∃ A : U ≃ₗ[K] U, ∀ u, X (A u) = Y u := by
  obtain ⟨J, hJ⟩ := reframe_pseudoinverse X
  obtain ⟨L, hL⟩ := reframe_pseudoinverse Y
  obtain ⟨e⟩ := reframe_ker_equiv X Y hr
  -- Projektion der Quelle auf den Kern von `Y`.
  have hmem : ∀ u, (LinearMap.id - L ∘ₗ Y : U →ₗ[K] U) u ∈ LinearMap.ker Y := by
    intro u
    rw [LinearMap.mem_ker]
    change Y (u - L (Y u)) = 0
    rw [map_sub, hL, sub_self]
  obtain ⟨P, hP⟩ : ∃ P : U →ₗ[K] LinearMap.ker Y,
      ∀ u, ((P u : LinearMap.ker Y) : U) = u - L (Y u) :=
    ⟨(LinearMap.id - L ∘ₗ Y : U →ₗ[K] U).codRestrict (LinearMap.ker Y) hmem,
      fun _ => rfl⟩
  -- Zusammengesetzte Abbildung: Schnitt auf dem Bild, Isomorphismus auf dem Kern.
  obtain ⟨G, hG⟩ : ∃ G : U →ₗ[K] U,
      ∀ u, G u = J (Y u) + ((e (P u) : LinearMap.ker X) : U) :=
    ⟨J ∘ₗ Y + (LinearMap.ker X).subtype ∘ₗ e.toLinearMap ∘ₗ P, fun _ => rfl⟩
  -- Die Abbildung `G` überführt `X` in `Y`.
  have hXG : ∀ u, X (G u) = Y u := by
    intro u
    have hu : Y u ∈ LinearMap.range X := by
      rw [hr]
      exact LinearMap.mem_range_self Y u
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hu
    have h1 : X (J (Y u)) = Y u := by
      rw [← hw]
      exact hJ w
    have h2 : X ((e (P u) : LinearMap.ker X) : U) = 0 :=
      LinearMap.mem_ker.mp (e (P u)).property
    rw [hG, map_add, h1, h2, add_zero]
  -- Die Abbildung `G` ist injektiv.
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).mpr ?_
    intro u hu
    have hY : Y u = 0 := by
      rw [← hXG u, hu, map_zero]
    have h1 : ((e (P u) : LinearMap.ker X) : U) = 0 := by
      have h := hG u
      rw [hu, hY, map_zero, zero_add] at h
      exact h.symm
    have h2 : P u = 0 := by
      apply e.injective
      rw [map_zero]
      exact Subtype.ext h1
    have h3 := hP u
    rw [h2, hY, map_zero, sub_zero] at h3
    exact h3.symm
  -- In endlicher Dimension ist `G` damit bijektiv.
  have hbij : Function.Bijective G :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨LinearEquiv.ofBijective G hbij, fun u => ?_⟩
  rw [LinearEquiv.ofBijective_apply]
  exact hXG u

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-- Zwei Abbildungen `Vec k → V` mit gleichem Bild unterscheiden sich nur um
einen Rahmenwechsel aus `First k`. -/
theorem reframe [Module.Finite F V] (X Y : Vec k →ₗ[F] V)
    (hr : LinearMap.range X = LinearMap.range Y) :
    ∃ A : First k, ∀ v, X (A v) = Y v :=
  reframe_general X Y hr

/-- Ein Rahmenwechsel verändert das Bild nicht. -/
theorem range_eq_of_reframe (X Y : Vec k →ₗ[F] V) (A : First k)
    (hA : ∀ v, X (A v) = Y v) :
    LinearMap.range X = LinearMap.range Y := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨A.symm u, (hA (A.symm u)).symm.trans
      (congrArg X (A.apply_symm_apply u))⟩
  · rintro ⟨u, rfl⟩
    exact ⟨A u, hA u⟩

/-- Die Bahnen unter Rahmenwechsel sind genau die Fasern der Bildabbildung. -/
theorem range_eq_iff_reframe [Module.Finite F V] (X Y : Vec k →ₗ[F] V) :
    LinearMap.range X = LinearMap.range Y ↔
      ∃ A : First k, ∀ v, X (A v) = Y v :=
  ⟨reframe X Y, fun ⟨A, hA⟩ => range_eq_of_reframe X Y A hA⟩

end Gruppen2048.Binary.Third.Interval
