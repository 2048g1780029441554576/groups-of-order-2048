module

public import Gruppen2048.CubicExpand
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Beseitigung des konstanten Anteils nach einer Verschiebung.
Zu einer linearen Abbildung T und einem Vektor a mit B a (T a) = 0 wird
eine lineare Abbildung U angegeben, so dass der verschobene Ausdruck
B (x+a) (T (x+a)) gleich B x (U x) + B a (U x) ist. Die Korrektur
benutzt einen Vektor v mit B a v = 1. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Im Zweierkörper ist eins plus eins gleich null. -/
theorem translate_one_add_one : (1 + 1 : F) = 0 := by decide

/-- Die skalare Korrekturidentität: Der gemischte Term tritt doppelt auf
und verschwindet daher. -/
theorem translate_correction (p q : F) : p * q + q * (p + 1) = q := by
  calc
    p * q + q * (p + 1) = (1 + 1) * (p * q) + q := by ring
    _ = q := by rw [translate_one_add_one, zero_mul, zero_add]

/-- Eine von null verschiedene Linearform nimmt den Wert eins an. -/
theorem exists_dual_eq_one (l : Module.Dual F (Vec e)) (hl : l ≠ 0) :
    ∃ v : Vec e, l v = 1 := by
  by_contra hn
  apply hl
  apply LinearMap.ext
  intro v
  have h0 : l v = 0 := by
    rcases scalar_cases (l v) with h | h
    · exact h
    · exact (hn ⟨v, h⟩).elim
  exact h0.trans (LinearMap.zero_apply v).symm

/-- Die korrigierte lineare Abbildung
x ↦ T x + (B x v) • T a + (B x (T a)) • v. -/
noncomputable def translateMap (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (a : Vec d) (T : Vec d →ₗ[F] Vec e) (v : Vec e) : Vec d →ₗ[F] Vec e where
  toFun := fun x => T x + (B x v) • T a + (B x (T a)) • v
  map_add' := by
    intro x y
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' := by
    intro c x
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
      smul_add, RingHom.id_apply]

theorem translateMap_apply (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (a : Vec d) (T : Vec d →ₗ[F] Vec e) (v : Vec e) (x : Vec d) :
    translateMap B a T v x = T x + (B x v) • T a + (B x (T a)) • v := rfl

/-- Die Verschiebungsformel für die korrigierte Abbildung, sofern
B a (T a) = 0 und B a v = 1 gelten. -/
theorem translateMap_spec (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (a : Vec d) (T : Vec d →ₗ[F] Vec e) (v : Vec e)
    (h : B a (T a) = 0) (hv : B a v = 1) (x : Vec d) :
    B (x + a) (T (x + a)) =
      B x (translateMap B a T v x) + B a (translateMap B a T v x) := by
  have hs : B (x + a) = B x + B a := map_add B x a
  have hT : T (x + a) = T x + T a := map_add T x a
  -- Die linke Seite wird vollständig ausmultipliziert.
  have hleft : B (x + a) (T (x + a)) =
      B x (T x) + B a (T x) + B x (T a) := by
    rw [hs, hT, LinearMap.add_apply]
    simp only [map_add, h]
    ring
  -- Die rechte Seite enthält zusätzlich genau den Korrekturterm.
  have hright :
      B x (translateMap B a T v x) + B a (translateMap B a T v x) =
        B x (T x) + B a (T x) +
          (B x v * B x (T a) + B x (T a) * (B x v + 1)) := by
    rw [translateMap_apply]
    simp only [map_add, map_smul, smul_eq_mul, h, hv]
    ring
  rw [hleft, hright, translate_correction]

/-- Der konstante Anteil nach der Verschiebung um a lässt sich durch die
Wahl einer neuen linearen Abbildung beseitigen. -/
theorem remove_constant (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (a : Vec d) (T : Vec d →ₗ[F] Vec e) (h : B a (T a) = 0)
    (hz : B a = 0 → a = 0) :
    ∃ U : Vec d →ₗ[F] Vec e,
      ∀ x, B (x + a) (T (x + a)) = B x (U x) + B a (U x) := by
  by_cases hB : B a = 0
  · -- Hier ist a selbst null, und T kann unverändert bleiben.
    have ha : a = 0 := hz hB
    refine ⟨T, fun x => ?_⟩
    rw [hB, LinearMap.zero_apply, ha, add_zero, add_zero]
  · obtain ⟨v, hv⟩ := exists_dual_eq_one (B a) hB
    exact ⟨translateMap B a T v, translateMap_spec B a T v h hv⟩

/-- Ist B injektiv, so ist die Zusatzbedingung automatisch erfüllt. -/
theorem remove_constant_of_injective
    (B : Vec d →ₗ[F] Module.Dual F (Vec e)) (hB : Function.Injective B)
    (a : Vec d) (T : Vec d →ₗ[F] Vec e) (h : B a (T a) = 0) :
    ∃ U : Vec d →ₗ[F] Vec e,
      ∀ x, B (x + a) (T (x + a)) = B x (U x) + B a (U x) :=
  remove_constant B a T h (fun h0 => hB (h0.trans (map_zero B).symm))

end Gruppen2048.Binary.Third
