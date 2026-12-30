module

public import Gruppen2048.CubicExpand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Lineare Algebra für Abbildungen in den Dualraum. Jede lineare Abbildung
B in den Dualraum besitzt eine Pseudoinverse J mit B J B = B. Liegt ein
Funktional nicht im Bild von B, so wird es durch einen Vektor erkannt, auf
dem alle Funktionale aus dem Bild verschwinden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Zu jeder linearen Abbildung in den Dualraum gibt es eine lineare
Pseudoinverse. Man spaltet B über seinem Bild auf und setzt den Schnitt
auf den ganzen Dualraum fort. -/
theorem dual_pseudoinverse {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (B : V →ₗ[K] W) :
    ∃ J : W →ₗ[K] V, ∀ x, B (J (B x)) = B x := by
  -- Die Einschränkung auf das Bild ist surjektiv.
  have hsurj : LinearMap.range B.rangeRestrict = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  -- Linearer Schnitt über dem Bild.
  obtain ⟨s, hs⟩ :=
    LinearMap.exists_rightInverse_of_surjective B.rangeRestrict hsurj
  -- Fortsetzung des Schnitts auf den ganzen Dualraum.
  obtain ⟨J, hJ⟩ := LinearMap.exists_extend s
  refine ⟨J, fun x => ?_⟩
  have h1 : J (B x) = s (B.rangeRestrict x) :=
    LinearMap.congr_fun hJ (B.rangeRestrict x)
  have h2 : B.rangeRestrict (s (B.rangeRestrict x)) = B.rangeRestrict x :=
    LinearMap.congr_fun hs (B.rangeRestrict x)
  have h3 := congrArg Subtype.val h2
  rw [h1]
  exact h3

/-- Ein Funktional außerhalb des Bildes von B nimmt auf einem Vektor, der
von allen Funktionalen aus dem Bild annulliert wird, den Wert eins an. -/
theorem dual_outside (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (S : Module.Dual F (Vec e)) (hs : S ∉ LinearMap.range B) :
    ∃ w : Vec e, (∀ x, B x w = 0) ∧ S w = 1 := by
  -- Trennendes Funktional auf dem Dualraum.
  obtain ⟨f, hfS, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
  -- Wegen der Reflexivität ist es die Auswertung an einem Vektor.
  obtain ⟨w, hw⟩ := (Module.evalEquiv F (Vec e)).surjective f
  have hev : ∀ l : Module.Dual F (Vec e), f l = l w := by
    intro l
    rw [← hw]
    rfl
  refine ⟨w, fun x => ?_, ?_⟩
  · have hm : f (B x) ∈ (⊥ : Submodule F F) :=
      hf.le (Submodule.mem_map_of_mem (LinearMap.mem_range_self B x))
    have h0 : f (B x) = 0 := (Submodule.mem_bot F).mp hm
    exact (hev (B x)).symm.trans h0
  · have h1 : f S = 1 := (scalar_cases (f S)).resolve_left hfS
    exact (hev S).symm.trans h1

/-- Das Bild von B besteht genau aus den Funktionalen, die auf dem
gemeinsamen Kern aller Funktionale B x verschwinden. -/
theorem dual_mem_range_iff (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (S : Module.Dual F (Vec e)) :
    S ∈ LinearMap.range B ↔ ∀ w : Vec e, (∀ x, B x w = 0) → S w = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ w hw
    exact hw x
  · intro h
    by_contra hs
    obtain ⟨w, hw, h1⟩ := dual_outside B S hs
    have h0 : (1 : F) = 0 := h1.symm.trans (h w hw)
    exact absurd h0 (by decide)

end Gruppen2048.Binary.Third
