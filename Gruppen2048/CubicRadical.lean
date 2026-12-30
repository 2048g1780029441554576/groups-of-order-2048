module

public import Gruppen2048.CubicExpand
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Der radiale Anteil einer quadratischen Form. Auf dem Kern von B sei die
Polarform von q null. Dann ist die Einschränkung von q auf die Diagonale
des Kerns linear, und sie lässt sich über die Projektion x - J (B x) auf
den ganzen Raum fortsetzen. Eine solche Linearform kann anschließend durch
Abänderung der Abbildung T in Richtung eines Vektors w aufgenommen werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Jede additive Funktion in den Zweierkörper ist eine Linearform. -/
theorem radial_exists_dual (g : Vec d → F)
    (hg : ∀ x y, g (x + y) = g x + g y) :
    ∃ l : Module.Dual F (Vec d), ∀ x, l x = g x := by
  have hself : ∀ a : F, a = a + a → a = 0 := by decide
  have h0 : g 0 = 0 := by
    have h := hg 0 0
    rw [add_zero] at h
    exact hself _ h
  let l : Vec d →ₗ[F] F :=
    { toFun := g
      map_add' := hg
      map_smul' := by
        intro c x
        rcases scalar_cases c with hc | hc
        · subst hc
          simp [h0]
        · subst hc
          simp }
  exact ⟨l, fun _ => rfl⟩

/-- Verschwindet die Polarform von q auf dem Kern von B, so ist die
Diagonale von q nach Projektion auf den Kern eine Linearform. -/
theorem radial_linear
    (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (J : Module.Dual F (Vec e) →ₗ[F] Vec d)
    (hj : ∀ x, B (J (B x)) = B x)
    (q : Vec d →ₗ[F] Module.Dual F (Vec d))
    (hq : ∀ x y, B x = 0 → B y = 0 → q x y + q y x = 0) :
    ∃ l : Module.Dual F (Vec d),
      ∀ x, l x = q (x - J (B x)) (x - J (B x)) := by
  -- Die Projektion auf den Kern von B.
  obtain ⟨P, hP⟩ : ∃ P : Vec d →ₗ[F] Vec d, ∀ x, P x = x - J (B x) :=
    ⟨LinearMap.id - J.comp B, fun x => rfl⟩
  have hB : ∀ x, B (P x) = 0 := by
    intro x
    rw [hP, map_sub, hj, sub_self]
  -- Additivität von q im ersten Argument.
  have hqa : ∀ a b c : Vec d, q (a + b) c = q a c + q b c := by
    intro a b c
    simp only [map_add, LinearMap.add_apply]
  -- Die gemischten Terme heben sich auf dem Kern weg.
  have hadd : ∀ x y, q (P (x + y)) (P (x + y))
      = q (P x) (P x) + q (P y) (P y) := by
    intro x y
    have h := hq (P x) (P y) (hB x) (hB y)
    have hsum : q (P x + P y) (P x + P y)
        = (q (P x) (P x) + q (P y) (P y))
          + (q (P x) (P y) + q (P y) (P x)) := by
      rw [hqa, map_add (q (P x)) (P x) (P y), map_add (q (P y)) (P x) (P y)]
      abel
    rw [map_add P x y, hsum, h, add_zero]
  obtain ⟨l, hl⟩ := radial_exists_dual (fun x => q (P x) (P x)) hadd
  refine ⟨l, fun x => ?_⟩
  rw [← hP x]
  exact hl x

/-- Eine Linearform l wird durch Abänderung von T längs w aufgenommen.
Dabei liegt w im gemeinsamen Kern aller B x, und S nimmt auf w den
Wert eins an. -/
theorem inject_radial
    (B : Vec d →ₗ[F] Module.Dual F (Vec e))
    (S : Module.Dual F (Vec e)) (w : Vec e)
    (hw : ∀ x, B x w = 0) (hs : S w = 1)
    (T : Vec d →ₗ[F] Vec e) (l : Module.Dual F (Vec d)) :
    ∃ U : Vec d →ₗ[F] Vec e,
      ∀ x, B x (T x) + l x = B x (U x) + S (U x) := by
  -- Der Korrekturkoeffizient als Linearform.
  obtain ⟨m, hm⟩ : ∃ m : Vec d →ₗ[F] F, ∀ x, m x = l x - S (T x) :=
    ⟨l - LinearMap.comp S T, fun x => rfl⟩
  -- Die abgeänderte Abbildung.
  obtain ⟨U, hU⟩ : ∃ U : Vec d →ₗ[F] Vec e, ∀ x, U x = T x + m x • w :=
    ⟨T + LinearMap.smulRight m w, fun x => rfl⟩
  have hsm : ∀ (f : Module.Dual F (Vec e)) (c : F) (v : Vec e),
      f (c • v) = c * f v := by
    intro f c v
    rw [map_smul, smul_eq_mul]
  refine ⟨U, fun x => ?_⟩
  have h1 : B x (U x) = B x (T x) := by
    rw [hU, map_add (B x) (T x) (m x • w), hsm, hw, mul_zero, add_zero]
  have h2 : S (U x) = l x := by
    rw [hU, map_add S (T x) (m x • w), hsm, hs, mul_one, hm]
    abel
  rw [h1, h2]

end Gruppen2048.Binary.Third
