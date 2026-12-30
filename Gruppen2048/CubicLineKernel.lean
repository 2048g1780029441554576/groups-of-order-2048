module

public import Gruppen2048.CubicBase
public import Mathlib.Algebra.Module.Equiv.Basic

/-! Korrekturterme entlang einer Linearform über dem Zweierkörper.
Für eine Linearform `l` ist der Ausdruck `b x + l x * b x` genau die
Einschränkung von `b` auf den Kern von `l`. Zwei Linearformen `b` und `c`
liefern daher denselben Ausdruck genau dann, wenn sie auf dem Kern von `l`
übereinstimmen, also wenn `b = c` oder `b = c + l` gilt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-! ### Rechenregeln im Zweierkörper

Die Hilfssätze sind privat, damit das Modul nur `CubicBase` benötigt und
keine Namen anderer Module verdeckt. -/

private theorem line_scalar_cases : ∀ t : F, t = 0 ∨ t = 1 := by decide

private theorem line_scalar_double : ∀ p : F, p + p = 0 := by decide

private theorem line_scalar_shift :
    ∀ p q r s : F, p + r = q + s → p = q + (r + s) := by decide

private theorem line_scalar_absorb :
    ∀ p t : F, (p + t) + t * (p + t) = p + t * p := by decide

/-! ### Beschreibung durch den Kern -/

/-- Die Korrekturterme stimmen genau dann überein, wenn die beiden
Linearformen auf dem Kern von `l` übereinstimmen. -/
theorem line_correction_iff_kernel (l b c : Vec d →ₗ[F] F) :
    (∀ x, b x + l x * b x = c x + l x * c x) ↔
      ∀ x, l x = 0 → b x = c x := by
  constructor
  · intro hx x h0
    simpa only [h0, zero_mul, add_zero] using hx x
  · intro hk x
    rcases line_scalar_cases (l x) with h0 | h1
    · rw [hk x h0]
    · rw [h1, one_mul, one_mul, line_scalar_double (b x),
        line_scalar_double (c x)]

/-- Stimmen `b` und `c` auf dem Kern von `l` überein und ist `l a = 1`,
so unterscheiden sie sich nur um ein skalares Vielfaches von `l`. -/
theorem eq_add_mul_of_kernel (l b c : Vec d →ₗ[F] F) (a : Vec d)
    (ha : l a = 1) (hk : ∀ x, l x = 0 → b x = c x) (x : Vec d) :
    b x = c x + l x * (b a + c a) := by
  have hone : (1 + 1 : F) = 0 := by decide
  rcases line_scalar_cases (l x) with h0 | h1
  · rw [h0, zero_mul, add_zero]
    exact hk x h0
  · -- Verschiebung um `a` führt in den Kern von `l`.
    have hs : l (x + a) = 0 := by
      rw [map_add, h1, ha, hone]
    have hv : b (x + a) = c (x + a) := hk (x + a) hs
    rw [map_add, map_add] at hv
    rw [h1, one_mul]
    exact line_scalar_shift _ _ _ _ hv

/-! ### Hauptsatz -/

/-- Gleiche Korrekturterme bedeuten `b = c` oder `b = c + l`. -/
theorem line_correction_iff (l b c : Vec d →ₗ[F] F) (a : Vec d)
    (ha : l a = 1) :
    (∀ x, b x + l x * b x = c x + l x * c x) ↔ b = c ∨ b = c + l := by
  constructor
  · intro hx
    have hgen := eq_add_mul_of_kernel l b c a ha
      ((line_correction_iff_kernel l b c).mp hx)
    rcases line_scalar_cases (b a + c a) with h0 | h1
    · left
      refine LinearMap.ext fun x => ?_
      have hv := hgen x
      rw [h0, mul_zero, add_zero] at hv
      exact hv
    · right
      refine LinearMap.ext fun x => ?_
      have hv := hgen x
      rw [h1, mul_one] at hv
      rw [LinearMap.add_apply]
      exact hv
  · intro hbc x
    rcases hbc with hb | hb
    · rw [hb]
    · rw [hb, LinearMap.add_apply]
      exact line_scalar_absorb (c x) (l x)

/-- Fassung mit einem Skalar: Die Lösungen bilden die Gerade durch `c`
in Richtung `l`. -/
theorem line_correction_iff_exists (l b c : Vec d →ₗ[F] F) (a : Vec d)
    (ha : l a = 1) :
    (∀ x, b x + l x * b x = c x + l x * c x) ↔ ∃ t : F, b = c + t • l := by
  rw [line_correction_iff l b c a ha]
  constructor
  · intro hbc
    rcases hbc with hb | hb
    · exact ⟨0, by rw [hb, zero_smul, add_zero]⟩
    · exact ⟨1, by rw [hb, one_smul]⟩
  · rintro ⟨t, hb⟩
    rcases line_scalar_cases t with h0 | h1
    · left
      rw [h0, zero_smul, add_zero] at hb
      exact hb
    · right
      rw [h1, one_smul] at hb
      exact hb

/-- Der Korrekturterm verschwindet genau für `b = 0` und `b = l`. -/
theorem line_correction_zero_iff (l b : Vec d →ₗ[F] F) (a : Vec d)
    (ha : l a = 1) :
    (∀ x, b x + l x * b x = 0) ↔ b = 0 ∨ b = l := by
  have hv := line_correction_iff l b 0 a ha
  simpa only [LinearMap.zero_apply, mul_zero, add_zero, zero_add] using hv

/-! ### Transport unter linearen Äquivalenzen -/

/-- Eine lineare Äquivalenz, die `l` erhält, erhält auch die Gleichheit
der Korrekturterme. -/
theorem line_correction_transport (l b c : Vec d →ₗ[F] F)
    (P : Vec d ≃ₗ[F] Vec d) (hP : ∀ x, l (P x) = l x) :
    (∀ x, b (P x) + l x * b (P x) = c (P x) + l x * c (P x)) ↔
      ∀ x, b x + l x * b x = c x + l x * c x := by
  constructor
  · intro hx x
    have hl : l (P.symm x) = l x := by
      have hq := hP (P.symm x)
      rw [P.apply_symm_apply] at hq
      exact hq.symm
    have hv := hx (P.symm x)
    rw [P.apply_symm_apply, hl] at hv
    exact hv
  · intro hx x
    have hv := hx (P x)
    rw [hP] at hv
    exact hv

/-- Vergleich einer zurückgezogenen Linearform mit einer festen
Linearform `c`. -/
theorem line_correction_comp_iff (l b c : Vec d →ₗ[F] F)
    (P : Vec d ≃ₗ[F] Vec d) (a : Vec d) (ha : l a = 1) :
    (∀ x, b (P x) + l x * b (P x) = c x + l x * c x) ↔
      b.comp P.toLinearMap = c ∨ b.comp P.toLinearMap = c + l := by
  have hv := line_correction_iff l (b.comp P.toLinearMap) c a ha
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hv

/-- Die Alternative `b = c` oder `b = c + l` ist unter dem Zurückziehen
entlang einer `l` erhaltenden Äquivalenz invariant. -/
theorem line_alternative_comp_iff (l b c : Vec d →ₗ[F] F)
    (P : Vec d ≃ₗ[F] Vec d) (hP : ∀ x, l (P x) = l x) (a : Vec d)
    (ha : l a = 1) :
    (b.comp P.toLinearMap = c.comp P.toLinearMap ∨
        b.comp P.toLinearMap = c.comp P.toLinearMap + l) ↔
      b = c ∨ b = c + l := by
  have hv := line_correction_iff l (b.comp P.toLinearMap)
    (c.comp P.toLinearMap) a ha
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hv
  exact hv.symm.trans
    ((line_correction_transport l b c P hP).trans
      (line_correction_iff l b c a ha))

/-- Der zurückgezogene Korrekturterm verschwindet genau für `b = 0`
und `b = l`. -/
theorem line_correction_zero_transport (l b : Vec d →ₗ[F] F)
    (P : Vec d ≃ₗ[F] Vec d) (hP : ∀ x, l (P x) = l x) (a : Vec d)
    (ha : l a = 1) :
    (∀ x, b (P x) + l x * b (P x) = 0) ↔ b = 0 ∨ b = l := by
  have hv := (line_correction_transport l b 0 P hP).trans
    (line_correction_iff l b 0 a ha)
  simpa only [LinearMap.zero_apply, mul_zero, add_zero, zero_add] using hv

end Gruppen2048.Binary.Third
