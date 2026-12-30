module

public import Gruppen2048.Scalar
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Sechzehn verschiedene skalare Formen in Dimension zehn

Zwei Isometrieinvarianten genügen zum Unterscheiden der Beispiele. Die
erste zählt die Vektoren im Radikal der Polarform, die zweite zählt die
Nullstellen mit Gewicht +1 und die übrigen Vektoren mit Gewicht −1.
Beide Größen multiplizieren sich bei orthogonalen Summen. Daher genügt
es, die vier verwendeten Formen auf einer binären Ebene auszuwerten.
-/

@[expose] public section

namespace Gruppen2048.Binary

namespace ScalarLower

variable {U V : Type} [AddCommGroup U] [AddCommGroup V] [Fintype U] [Fintype V]

def inRad (q : U → F) (x : U) : ℕ :=
  if ∀ y, polar q x y = 0 then 1 else 0

def sign (a : F) : ℤ := if a = 0 then 1 else -1

def signature (q : U → F) : ℕ × ℤ :=
  (∑ x, inRad q x, ∑ x, sign (q x))

/-- Ein linearer Koordinatenwechsel erhält die beiden Summen. -/
theorem signature_iso [Module F U] [Module F V] (e : U ≃ₗ[F] V)
    (q : U → F) (r : V → F) (h : ∀ x, q x = r (e x)) :
    signature q = signature r := by
  have hr (x : U) : inRad q x = inRad r (e x) := by
    have hp : (∀ y, polar q x y = 0) ↔ ∀ z, polar r (e x) z = 0 := by
      rw [e.surjective.forall]
      simp only [polar, h, map_add]
    simp only [inRad, hp]
  unfold signature
  congr 1
  · simp only [hr]
    exact e.toEquiv.sum_comp (inRad r)
  · simp only [h]
    exact e.toEquiv.sum_comp (fun y ↦ sign (r y))

private def orth (q : U → F) (r : V → F) (x : U × V) : F := q x.1 + r x.2

omit [Fintype U] [Fintype V] in
private theorem polar_orth (q : U → F) (r : V → F) (x y : U × V) :
    polar (orth q r) x y = polar q x.1 y.1 + polar r x.2 y.2 := by
  simp only [polar, orth, Prod.fst_add, Prod.snd_add]
  abel

omit [Fintype U] [Fintype V] in
private theorem quad_orth {q : U → F} {r : V → F} (hq : IsQuad q) (hr : IsQuad r) :
    IsQuad (orth q r) := by
  refine ⟨by simp [orth, hq.1, hr.1], ?_⟩
  intro x y z
  rw [polar_orth, polar_orth, polar_orth, Prod.fst_add, Prod.snd_add, hq.2, hr.2,
    add_add_add_comm]

/-- Das Radikal einer orthogonalen Summe ist das Produkt der Radikale. -/
private theorem inRad_orth {q : U → F} {r : V → F} (hq : IsQuad q) (hr : IsQuad r)
    (x : U) (y : V) :
    inRad (orth q r) (x, y) = inRad q x * inRad r y := by
  have iff_rad : (∀ z, polar (orth q r) (x, y) z = 0) ↔
      (∀ u, polar q x u = 0) ∧ (∀ v, polar r y v = 0) := by
    constructor
    · intro h
      constructor
      · intro u
        simpa [polar_orth, polar, hr.1, orth, hq.1] using h (u, 0)
      · intro v
        simpa [polar_orth, polar, hq.1, orth, hr.1] using h (0, v)
    · rintro ⟨hu, hv⟩ z
      rw [polar_orth, hu, hv, add_zero]
  simp only [inRad, iff_rad]
  split_ifs <;> simp_all

private theorem sign_add : ∀ x y : F, sign (x + y) = sign x * sign y := by decide

private theorem signature_orth {q : U → F} {r : V → F} (hq : IsQuad q) (hr : IsQuad r) :
    signature (orth q r) = signature q * signature r := by
  rw [signature, signature, signature, Prod.mk_mul_mk, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_mul]
    simp only [inRad_orth hq hr, Finset.mul_sum]
  · rw [Finset.sum_mul]
    simp only [orth, sign_add, Finset.mul_sum]

def Realized (W : Type) [AddCommGroup W] [Fintype W] (s : ℕ × ℤ) : Prop :=
  ∃ q : W → F, IsQuad q ∧ signature q = s

theorem combine {s t : ℕ × ℤ} (h : Realized U s) (j : Realized V t) :
    Realized (U × V) (s * t) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨r, hr, rfl⟩ := j
  exact ⟨orth q r, quad_orth hq hr, signature_orth hq hr⟩

abbrev Plane := F × F

theorem zero_plane : Realized Plane (4, 4) :=
  ⟨fun _ ↦ 0, by unfold IsQuad; decide, by decide⟩

private theorem linear_plane : Realized Plane (4, 0) :=
  ⟨fun x ↦ x.1, by unfold IsQuad; decide, by decide⟩

theorem hyperbolic_plane : Realized Plane (1, 2) :=
  ⟨fun x ↦ x.1 * x.2, by unfold IsQuad; decide, by decide⟩

theorem anisotropic_plane : Realized Plane (1, -2) :=
  ⟨fun x ↦ x.1 + x.2 + x.1 * x.2, by unfold IsQuad; decide, by decide⟩

private abbrev Space := Plane × Plane × Plane × Plane × Plane

/-- Signaturen nach abnehmender Radikalgröße, einschließlich der Nullform. -/
private def table : Fin 16 → ℕ × ℤ :=
  ![(1024, 1024), (1024, 0),
    (256, 512), (256, -512), (256, 0),
    (64, 256), (64, -256), (64, 0),
    (16, 128), (16, -128), (16, 0),
    (4, 64), (4, -64), (4, 0),
    (1, 32), (1, -32)]

private theorem distinct : Function.Injective table := by
  change ∀ i j : Fin 16, table i = table j → i = j
  decide

private theorem five_planes (i : Fin 16) : Realized Space (table i) := by
  have z := zero_plane
  have l := linear_plane
  have h := hyperbolic_plane
  have a := anisotropic_plane
  have z2 := combine z z
  have z3 := combine z z2
  have z4 := combine z z3
  fin_cases i
  · exact combine z z4
  · exact combine l z4
  · exact combine h z4
  · exact combine a z4
  · exact combine h (combine l z3)
  · exact combine h (combine h z3)
  · exact combine h (combine a z3)
  · exact combine h (combine h (combine l z2))
  · exact combine h (combine h (combine h z2))
  · exact combine h (combine h (combine a z2))
  · exact combine h (combine h (combine h (combine l z)))
  · exact combine h (combine h (combine h (combine h z)))
  · exact combine h (combine h (combine h (combine a z)))
  · exact combine h (combine h (combine h (combine h l)))
  · exact combine h (combine h (combine h (combine h h)))
  · exact combine h (combine h (combine h (combine h a)))

/-- Übertragung von den fünf Ebenen auf den Standardraum. -/
private theorem realize (i : Fin 16) : ∃ q : Scalar 10, signature q.val = table i := by
  have hd : Module.finrank F (Vec 10) = Module.finrank F Space := by
    simp only [Vec, Space, Plane, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_prod, Module.finrank_self]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd
  obtain ⟨q, hq, hs⟩ := five_planes i
  have h : IsQuad (fun x ↦ q (e x)) := by
    refine ⟨by simp only [map_zero, hq.1], ?_⟩
    intro x y z
    simp only [polar, map_add]
    exact hq.2 (e x) (e y) (e z)
  exact ⟨⟨_, h⟩, (signature_iso e _ q (fun _ ↦ rfl)).trans hs⟩

end ScalarLower

open ScalarLower in
/-- In Dimension zehn gibt es mindestens sechzehn Isometrieklassen
skalarer quadratischer Formen, wenn die Nullform mitgezählt wird. -/
theorem scalar_lower : 16 ≤ Nat.card (ScalarTypes 10) := by
  choose q hq using realize
  have h : Function.Injective (fun i ↦ scalarClass (q i)) := by
    intro i j he
    obtain ⟨e, heq⟩ := (scalarClass_eq _ _).mp he
    apply distinct
    rw [← hq i, ← hq j]
    exact signature_iso e _ _ heq
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ h

end Gruppen2048.Binary
