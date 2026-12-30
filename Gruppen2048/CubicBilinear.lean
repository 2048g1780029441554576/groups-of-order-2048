module

public import Gruppen2048.CubicExpand
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Zerlegung der Diagonale einer Bilinearform entlang einer linearen
Abbildung B in den Dualraum. Ist J eine lineare Abbildung in der
Gegenrichtung, so unterscheidet sich q x x von seinem Wert auf dem Rest
x - J (B x) nur um eine Auswertung B x (T x) mit linearem T. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Jede lineare Abbildung in den Bidualraum wird durch eine lineare
Abbildung in den Raum selbst dargestellt. -/
theorem exists_bidual_lift
    (H : Vec d →ₗ[F] Module.Dual F (Module.Dual F (Vec e))) :
    ∃ T : Vec d →ₗ[F] Vec e,
      ∀ (x : Vec d) (φ : Module.Dual F (Vec e)), φ (T x) = H x φ := by
  refine ⟨LinearMap.comp (Module.evalEquiv F (Vec e)).symm.toLinearMap H,
    fun x φ => ?_⟩
  exact LinearMap.congr_fun
    ((Module.evalEquiv F (Vec e)).apply_symm_apply (H x)) φ

/-- Die Korrekturpaarung: linear in x und linear in der Linearform w. -/
noncomputable def quotientPairing
    (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (J : Module.Dual F (Vec e) →ₗ[F] Vec d)
    (q : Vec d →ₗ[F] Module.Dual F (Vec d)) :
    Vec d →ₗ[F] Module.Dual F (Module.Dual F (Vec e)) :=
  LinearMap.mk₂ F
    (fun (x : Vec d) (w : Module.Dual F (Vec e)) =>
      q (J w) x + q (x - J (B x)) (J w))
    (by
      intro x x' w
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      abel)
    (by
      intro c x w
      simp only [map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, smul_eq_mul]
      ring)
    (by
      intro x w w'
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      abel)
    (by
      intro c x w
      simp only [map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, smul_eq_mul]
      ring)

theorem quotientPairing_apply
    (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (J : Module.Dual F (Vec e) →ₗ[F] Vec d)
    (q : Vec d →ₗ[F] Module.Dual F (Vec d))
    (x : Vec d) (w : Module.Dual F (Vec e)) :
    quotientPairing B J q x w = q (J w) x + q (x - J (B x)) (J w) :=
  rfl

/-- Die Diagonale von q ist bis auf eine Auswertung von B x an einer
linearen Funktion von x durch den Rest x - J (B x) bestimmt. Die
Bedingung B J B = B wird hierfür nicht benötigt. -/
theorem bilinear_quotient
    (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (J : Module.Dual F (Vec e) →ₗ[F] Vec d)
    (q : Vec d →ₗ[F] Module.Dual F (Vec d)) :
    ∃ T : Vec d →ₗ[F] Vec e,
      ∀ x, q x x = B x (T x) + q (x - J (B x)) (x - J (B x)) := by
  obtain ⟨T, hT⟩ := exists_bidual_lift (quotientPairing B J q)
  refine ⟨T, fun x => ?_⟩
  rw [hT x (B x), quotientPairing_apply]
  simp only [map_sub, LinearMap.sub_apply]
  abel

/-- Unter der Bedingung B J B = B liegt der Rest im Kern von B. -/
theorem quotient_rest_ker
    (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (J : Module.Dual F (Vec e) →ₗ[F] Vec d)
    (hj : ∀ x, B (J (B x)) = B x) (x : Vec d) :
    B (x - J (B x)) = 0 := by
  rw [map_sub, hj, sub_self]

/-- Verschwindet die Diagonale von q auf dem Kern von B, so ist sie
vollständig eine Auswertung von B an einer linearen Abbildung. -/
theorem bilinear_quotient_of_ker
    (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (J : Module.Dual F (Vec e) →ₗ[F] Vec d)
    (hj : ∀ x, B (J (B x)) = B x)
    (q : Vec d →ₗ[F] Module.Dual F (Vec d))
    (hq : ∀ y, B y = 0 → q y y = 0) :
    ∃ T : Vec d →ₗ[F] Vec e, ∀ x, q x x = B x (T x) := by
  obtain ⟨T, hT⟩ := bilinear_quotient B J q
  refine ⟨T, fun x => ?_⟩
  have h := hT x
  rw [hq _ (quotient_rest_ker B J hj x), add_zero] at h
  exact h

end Gruppen2048.Binary.Third
