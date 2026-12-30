module

public import Gruppen2048.CubicTensorDefs
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Der Zeilenraum einer Tensorabbildung

Zu einer Abbildung `t : TensorFn d` gehört der Unterraum `tensorRows t` aller
Koeffizientenspalten, deren quadratische Abbildung über `t` faktorisiert.
Die Bedingung `tensorIn t E` zerfällt in die Lösbarkeit ohne Einschränkung
und die Inklusion `tensorRows t ≤ E`. Im lösbaren Fall stimmt die Dimension
von `tensorRows t` mit der Dimension von `tensorSpan t` überein.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Zu verschwindenden Koeffizienten gehört die Nullabbildung. -/
theorem tensor_diag_zero (x : Vec d) : diag (0 : Coeffs d) x = 0 := by
  simp only [diag, bil, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

/-- Die quadratische Abbildung ist additiv in den Koeffizienten. -/
theorem tensor_diag_add (a b : Coeffs d) (x : Vec d) :
    diag (a + b) x = diag a x + diag b x := by
  simp only [diag, bil, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Ein Vektor der Länge eins ist durch seinen Skalar bestimmt. -/
theorem tensor_from_to (v : Vec 1) : fromField (toField v) = v :=
  toField_inj (toField_from (toField v))

/-- Alle Koeffizientenspalten, deren quadratische Abbildung linear über `t`
faktorisiert. -/
def tensorRows (t : TensorFn d) : Submodule F (Coeffs d) where
  carrier := {a | ∃ U : Target d →ₗ[F] Vec 1, ∀ x, diag a x = U (t x)}
  zero_mem' := ⟨0, fun x => tensor_diag_zero x⟩
  add_mem' := by
    rintro a b ⟨U, hU⟩ ⟨V, hV⟩
    refine ⟨U + V, fun x => ?_⟩
    simp only [tensor_diag_add, hU, hV, LinearMap.add_apply]
  smul_mem' := by
    rintro c a ⟨U, hU⟩
    refine ⟨c • U, fun x => ?_⟩
    simp only [tensor_diag_smul, hU, LinearMap.smul_apply]

/-- Die definierende Eigenschaft des Zeilenraums. -/
theorem mem_tensorRows (t : TensorFn d) (a : Coeffs d) :
    a ∈ tensorRows t ↔ ∃ U : Target d →ₗ[F] Vec 1, ∀ x, diag a x = U (t x) :=
  Iff.rfl

/-- Die Lösbarkeit in `E` bedeutet Lösbarkeit überhaupt zusammen mit der
Inklusion des Zeilenraums in `E`. -/
theorem tensor_in_iff (t : TensorFn d) (E : Submodule F (Coeffs d)) :
    tensorIn t E ↔ tensorIn t ⊤ ∧ tensorRows t ≤ E := by
  constructor
  · intro h
    refine ⟨fun U => ?_, ?_⟩
    · obtain ⟨a, _, ha⟩ := h U
      exact ⟨a, Submodule.mem_top, ha⟩
    · intro a ha
      obtain ⟨U, hU⟩ := (mem_tensorRows t a).mp ha
      obtain ⟨b, hb, hbU⟩ := h U
      -- Die Koeffizienten sind durch die quadratische Abbildung bestimmt.
      have hab : a = b :=
        diag_injective (funext fun x => (hU x).trans (hbU x).symm)
      rw [hab]
      exact hb
  · rintro ⟨h, hE⟩ U
    obtain ⟨a, _, ha⟩ := h U
    exact ⟨a, hE ((mem_tensorRows t a).mpr ⟨U, ha⟩), ha⟩

/-- Die zu einer Linearform auf dem Zielraum gewählten Koeffizienten. -/
noncomputable def tensorRowCoeffs (t : TensorFn d) (h : tensorIn t ⊤)
    (φ : Module.Dual F (Target d)) : Coeffs d :=
  Classical.choose (h (fromField.comp φ))

/-- Die gewählten Koeffizienten stellen die zurückgezogene Linearform dar. -/
theorem tensorRowCoeffs_diag (t : TensorFn d) (h : tensorIn t ⊤)
    (φ : Module.Dual F (Target d)) (x : Vec d) :
    diag (tensorRowCoeffs t h φ) x = fromField (φ (t x)) :=
  (Classical.choose_spec (h (fromField.comp φ))).2 x

/-- Die Auswahl der Koeffizienten ist wegen ihrer Eindeutigkeit linear. -/
noncomputable def tensorRowMap (t : TensorFn d) (h : tensorIn t ⊤) :
    Module.Dual F (Target d) →ₗ[F] Coeffs d where
  toFun := tensorRowCoeffs t h
  map_add' φ ψ := by
    refine diag_injective (funext fun x => ?_)
    rw [tensor_diag_add (tensorRowCoeffs t h φ) (tensorRowCoeffs t h ψ) x,
      tensorRowCoeffs_diag t h (φ + ψ) x, tensorRowCoeffs_diag t h φ x,
      tensorRowCoeffs_diag t h ψ x]
    exact fromField.map_add (φ (t x)) (ψ (t x))
  map_smul' c φ := by
    refine diag_injective (funext fun x => ?_)
    rw [RingHom.id_apply, tensor_diag_smul c (tensorRowCoeffs t h φ) x,
      tensorRowCoeffs_diag t h (c • φ) x, tensorRowCoeffs_diag t h φ x]
    exact fromField.map_smul c (φ (t x))

/-- Das Bild der Auswahlabbildung ist der gesamte Zeilenraum. -/
theorem tensorRowMap_range (t : TensorFn d) (h : tensorIn t ⊤) :
    LinearMap.range (tensorRowMap t h) = tensorRows t := by
  ext a
  constructor
  · rintro ⟨φ, rfl⟩
    exact (mem_tensorRows t _).mpr
      ⟨fromField.comp φ, fun x => tensorRowCoeffs_diag t h φ x⟩
  · intro ha
    obtain ⟨U, hU⟩ := (mem_tensorRows t a).mp ha
    refine LinearMap.mem_range.mpr ⟨toField.comp U, ?_⟩
    refine diag_injective (funext fun x => ?_)
    refine (tensorRowCoeffs_diag t h (toField.comp U) x).trans ?_
    rw [hU x]
    exact tensor_from_to (U (t x))

/-- Der Kern besteht genau aus den Linearformen, die auf dem Erzeugnis
von `t` verschwinden. -/
theorem tensorRowMap_ker (t : TensorFn d) (h : tensorIn t ⊤) :
    LinearMap.ker (tensorRowMap t h) = (tensorSpan t).dualAnnihilator := by
  ext φ
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro hφ w hw
    have h0 : tensorRowCoeffs t h φ = 0 := hφ
    have hz : ∀ x, φ (t x) = 0 := by
      intro x
      have hx := tensorRowCoeffs_diag t h φ x
      rw [h0, tensor_diag_zero] at hx
      exact (congrFun hx 0).symm
    have hle : tensorSpan t ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact SetLike.mem_coe.mpr (LinearMap.mem_ker.mpr (hz x))
    exact LinearMap.mem_ker.mp (hle hw)
  · intro hφ
    change tensorRowCoeffs t h φ = 0
    refine diag_injective (funext fun x => ?_)
    have hx : t x ∈ tensorSpan t :=
      Submodule.subset_span (Set.mem_range_self x)
    rw [tensorRowCoeffs_diag t h φ x, tensor_diag_zero, hφ (t x) hx, map_zero]

/-- Der Zeilenraum hat dieselbe Dimension wie das Erzeugnis von `t`. -/
theorem tensor_rows_finrank (t : TensorFn d) (h : tensorIn t ⊤) :
    Module.finrank F (tensorRows t) = Module.finrank F (tensorSpan t) := by
  -- Der Dualraum hat dieselbe Dimension wie der Zielraum.
  have hdual : Module.finrank F (Module.Dual F (Target d)) =
      Module.finrank F (Target d) := by
    exact Subspace.dual_finrank_eq
  -- Rangsatz für die Auswahlabbildung und Dimensionsformel des Annihilators.
  have hr := LinearMap.finrank_range_add_finrank_ker (tensorRowMap t h)
  rw [tensorRowMap_range t h, tensorRowMap_ker t h, hdual] at hr
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq (tensorSpan t)
  exact Nat.add_right_cancel (hr.trans hs.symm)

end Gruppen2048.Binary.Third
