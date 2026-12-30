module

public import Gruppen2048.CubicSpanAll
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Die Zeilenabbildung über einem festen Träger

Liegt das Erzeugnis `tensorSpan t` in einem Unterraum `L` des Zielraums, so
faktorisiert die Auswahlabbildung `tensorRowMap t` über den Quotienten des
Dualraums nach dem Annihilator von `L`. Dieser Quotient hat dieselbe Dimension
wie `L` und hängt nicht von `t` ab. Das Bild der induzierten Abbildung ist der
Zeilenraum `tensorRows t`, und sie ist genau dann injektiv, wenn `t` den
Unterraum `L` erzeugt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

/-- Der Quotient des Dualraums nach dem Annihilator von `L`. -/
abbrev Source (L : Submodule F (Target d)) :=
  Module.Dual F (Target d) ⧸ L.dualAnnihilator

/-- Linearformen, die auf `L` verschwinden, liegen im Kern der
Auswahlabbildung. -/
theorem annihilator_le_ker (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L) :
    L.dualAnnihilator ≤ LinearMap.ker (tensorRowMap t hq) := by
  rw [tensorRowMap_ker t hq]
  intro u hu
  rw [Submodule.mem_dualAnnihilator] at hu ⊢
  exact fun w hw => hu w (hs hw)

/-- Die auf dem Quotienten induzierte Zeilenabbildung. -/
noncomputable def rows (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L) : Source L →ₗ[F] Coeffs d :=
  Submodule.liftQ L.dualAnnihilator (tensorRowMap t hq)
    (annihilator_le_ker L t hq hs)

/-- Auf Klassen stimmt die induzierte Abbildung mit der Auswahlabbildung
überein. -/
theorem rows_mk (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L)
    (u : Module.Dual F (Target d)) :
    rows L t hq hs (L.dualAnnihilator.mkQ u) = tensorRowMap t hq u :=
  rfl

/-- Die quadratische Abbildung einer Zeile ist die zurückgezogene
Linearform. -/
theorem rows_diag (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L)
    (u : Module.Dual F (Target d)) (x : Vec d) :
    diag (rows L t hq hs (L.dualAnnihilator.mkQ u)) x = fromField (u (t x)) := by
  rw [rows_mk L t hq hs u]
  exact tensorRowCoeffs_diag t hq u x

/-- Das Bild der induzierten Abbildung ist der gesamte Zeilenraum. -/
theorem rows_range (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L) :
    LinearMap.range (rows L t hq hs) = tensorRows t := by
  rw [← tensorRowMap_range t hq]
  ext a
  constructor
  · intro ha
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp ha
    -- Jede Klasse besitzt einen Vertreter im Dualraum.
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective L.dualAnnihilator v
    exact LinearMap.mem_range.mpr ⟨u, (rows_mk L t hq hs u).symm.trans hv⟩
  · intro ha
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ha
    exact LinearMap.mem_range.mpr
      ⟨L.dualAnnihilator.mkQ u, (rows_mk L t hq hs u).trans hu⟩

/-- Der Quotient hat dieselbe Dimension wie `L`. -/
theorem source_finrank (L : Submodule F (Target d)) :
    Module.finrank F (Source L) = Module.finrank F L := by
  -- Der Dualraum hat dieselbe Dimension wie der Zielraum.
  have hdual : Module.finrank F (Module.Dual F (Target d)) =
      Module.finrank F (Target d) := by
    exact Subspace.dual_finrank_eq
  -- Dimensionsformeln für den Quotienten und für den Annihilator.
  have hquot := Submodule.finrank_quotient_add_finrank L.dualAnnihilator
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  exact Nat.add_right_cancel (hquot.trans (hdual.trans hann.symm))

/-- Die Dimension des Kerns misst, wie weit `tensorSpan t` von `L`
entfernt ist. -/
theorem rows_ker_finrank (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L) :
    Module.finrank F (LinearMap.ker (rows L t hq hs)) +
      Module.finrank F (tensorSpan t) = Module.finrank F L := by
  have hrange : Module.finrank F (LinearMap.range (rows L t hq hs)) =
      Module.finrank F (tensorSpan t) := by
    rw [rows_range L t hq hs]
    exact tensor_rows_finrank t hq
  have hr := LinearMap.finrank_range_add_finrank_ker (rows L t hq hs)
  rw [hrange] at hr
  exact (Nat.add_comm _ _).trans (hr.trans (source_finrank L))

/-- Der Kern verschwindet genau dann, wenn `t` den Unterraum `L` erzeugt. -/
theorem rows_ker_eq_bot_iff (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L) :
    LinearMap.ker (rows L t hq hs) = ⊥ ↔ tensorSpan t = L := by
  constructor
  · intro h
    -- Bei trivialem Kern stimmen die Dimensionen überein.
    have hk := rows_ker_finrank L t hq hs
    rw [h, finrank_bot, zero_add] at hk
    exact Submodule.eq_of_le_of_finrank_eq hs hk
  · intro h
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective L.dualAnnihilator v
    have hzero : tensorRowMap t hq u = 0 :=
      (rows_mk L t hq hs u).symm.trans (LinearMap.mem_ker.mp hv)
    -- Der Vertreter verschwindet auf dem Erzeugnis und damit auf `L`.
    have hu : u ∈ (tensorSpan t).dualAnnihilator := by
      rw [← tensorRowMap_ker t hq]
      exact LinearMap.mem_ker.mpr hzero
    rw [h] at hu
    exact (Submodule.mem_bot F).mpr
      ((Submodule.Quotient.mk_eq_zero L.dualAnnihilator).mpr hu)

/-- Die induzierte Abbildung ist genau dann injektiv, wenn `t` den
Unterraum `L` erzeugt. -/
theorem rows_injective_iff (L : Submodule F (Target d)) (t : TensorFn d)
    (hq : tensorIn t ⊤) (hs : tensorSpan t ≤ L) :
    Function.Injective (rows L t hq hs) ↔ tensorSpan t = L :=
  LinearMap.ker_eq_bot.symm.trans (rows_ker_eq_bot_iff L t hq hs)

end Gruppen2048.Binary.Third.Pairing.Fold
