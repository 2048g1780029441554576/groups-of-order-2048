module

public import Gruppen2048.CubicDual
public import Mathlib.Tactic.Abel

/-! Affine Fortsetzung. Eine Abbildung f, die auf der Faser B x = S affin ist,
stimmt auf dieser Faser mit einer linearen Abbildung überein. Vorausgesetzt
wird dabei nur f 0 = 0, was für den Fall S = 0 gebraucht wird. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

/-- Über dem Körper mit zwei Elementen ist jede additive Abbildung linear. -/
theorem linear_of_additive_field_two {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] (g : V → W)
    (hg : ∀ x y, g (x + y) = g x + g y) :
    ∃ U : V →ₗ[F] W, ∀ x, U x = g x := by
  -- Additive Abbildungen erhalten die Null.
  have hzero : g 0 = 0 := by
    have h1 := hg 0 0
    rw [add_zero] at h1
    have h2 : g 0 + g 0 = g 0 + 0 := by
      rw [add_zero]
      exact h1.symm
    exact add_left_cancel h2
  -- Als Skalare kommen nur null und eins vor.
  have hsmul : ∀ (c : F) (x : V), g (c • x) = c • g x := by
    intro c x
    rcases scalar_cases c with hc | hc
    · rw [hc, zero_smul, zero_smul]
      exact hzero
    · rw [hc, one_smul, one_smul]
  exact ⟨{ toFun := g, map_add' := hg, map_smul' := hsmul }, fun _ => rfl⟩

/-- Zu jedem Vektor S gibt es ein Funktional δ mit δ S • S = S. Für S ≠ 0
bedeutet dies δ S = 1, für S = 0 ist die Aussage leer. -/
theorem exists_functional_smul_self {W : Type} [AddCommGroup W] [Module F W]
    (S : W) : ∃ δ : W →ₗ[F] F, δ S • S = S := by
  -- Die lineare Abbildung, die einen Skalar c auf c • S schickt.
  obtain ⟨T, hT⟩ := linear_of_additive_field_two (fun c : F => c • S)
    (fun c e => add_smul c e S)
  have hT' : ∀ c : F, T c = c • S := hT
  -- Eine Pseudoinverse von T ist das gesuchte Funktional.
  have hex : ∃ J : W →ₗ[F] F, ∀ c, T (J (T c)) = T c := dual_pseudoinverse T
  obtain ⟨J, hJ⟩ := hex
  have h1 : T (1 : F) = S := (hT' 1).trans (one_smul F S)
  have h2 : T (J (T (1 : F))) = T (1 : F) := hJ 1
  rw [h1] at h2
  exact ⟨J, (hT' (J S)).symm.trans h2⟩

/-- Affine Fortsetzung: Ist f auf der Faser von B über S affin und gilt
f 0 = 0, so gibt es eine lineare Abbildung U, die auf der ganzen Faser mit f
übereinstimmt. -/
theorem affine_extend {d h : ℕ} {W : Type} [AddCommGroup W] [Module F W]
    (B : Vec d →ₗ[F] W) (S : W) (f : Vec d → Vec h) (h0 : f 0 = 0)
    (ha : ∀ a x y, B a = S → B x = 0 → B y = 0 →
      f (a + x + y) + f a = f (a + x) + f (a + y)) :
    ∃ U : Vec d →ₗ[F] Vec h, ∀ x, B x = S → U x = f x := by
  by_cases hS : ∃ x, B x = S
  · obtain ⟨x₀, hx₀⟩ := hS
    have hex : ∃ J : W →ₗ[F] Vec d, ∀ x, B (J (B x)) = B x :=
      dual_pseudoinverse B
    obtain ⟨J, hJ⟩ := hex
    -- Der Basispunkt J S liegt in der Faser über S.
    have hBa : B (J S) = S := by
      rw [← hx₀]
      exact hJ x₀
    -- Die Projektion x - J (B x) landet im Kern von B.
    have hker : ∀ x, B (x - J (B x)) = 0 := by
      intro x
      rw [map_sub B x (J (B x)), hJ x, sub_self]
    -- Der verschobene Anteil von f ist additiv.
    have hadd : ∀ x y,
        f (J S + ((x + y) - J (B (x + y)))) + f (J S) =
          (f (J S + (x - J (B x))) + f (J S)) +
            (f (J S + (y - J (B y))) + f (J S)) := by
      intro x y
      have hJB : J (B (x + y)) = J (B x) + J (B y) := by
        rw [map_add B x y, map_add J (B x) (B y)]
      have hxy : J S + ((x + y) - J (B (x + y))) =
          J S + (x - J (B x)) + (y - J (B y)) := by
        rw [hJB]
        abel
      have hf := ha (J S) (x - J (B x)) (y - J (B y)) hBa (hker x) (hker y)
      calc
        f (J S + ((x + y) - J (B (x + y)))) + f (J S)
            = f (J S + (x - J (B x)) + (y - J (B y))) + f (J S) := by
              rw [hxy]
        _ = f (J S + (x - J (B x))) + f (J S + (y - J (B y))) := hf
        _ = (f (J S + (x - J (B x))) + f (J S + (y - J (B y)))) +
              (f (J S) + f (J S)) := by
              rw [twice (f (J S)), add_zero]
        _ = (f (J S + (x - J (B x))) + f (J S)) +
              (f (J S + (y - J (B y))) + f (J S)) :=
              add_add_add_comm _ _ _ _
    obtain ⟨G, hG⟩ := linear_of_additive_field_two
      (fun x : Vec d => f (J S + (x - J (B x))) + f (J S)) hadd
    have hG' : ∀ x, G x = f (J S + (x - J (B x))) + f (J S) := hG
    -- Das Funktional δ erkennt die Faser über S.
    obtain ⟨δ, hδ⟩ := exists_functional_smul_self S
    have hEadd : ∀ x y : Vec d,
        δ (B (x + y)) • f (J S) =
          δ (B x) • f (J S) + δ (B y) • f (J S) := by
      intro x y
      rw [map_add B x y, map_add δ (B x) (B y), add_smul]
    obtain ⟨E, hE⟩ := linear_of_additive_field_two
      (fun x : Vec d => δ (B x) • f (J S)) hEadd
    have hE' : ∀ x, E x = δ (B x) • f (J S) := hE
    -- Auf der Faser liefert der Korrekturterm genau den Wert am Basispunkt.
    have hfa : δ S • f (J S) = f (J S) := by
      rcases scalar_cases (δ S) with h1 | h1
      · -- Hier ist S = 0, also auch der Basispunkt und sein Wert.
        have hS0 : S = 0 := by
          have h2 := hδ
          rw [h1, zero_smul] at h2
          exact h2.symm
        have hJS : J S = 0 := (congrArg (fun w => J w) hS0).trans (map_zero J)
        have hf0 : f (J S) = 0 := (congrArg f hJS).trans h0
        rw [hf0, smul_zero]
      · rw [h1, one_smul]
    refine ⟨G + E, fun x hx => ?_⟩
    -- Jeder Punkt der Faser ist Basispunkt plus Projektion.
    have hp : J S + (x - J (B x)) = x := by
      rw [hx]
      abel
    calc
      (G + E) x = G x + E x := LinearMap.add_apply G E x
      _ = (f x + f (J S)) + f (J S) := by
        rw [hG' x, hE' x, hp, hx, hfa]
      _ = f x := by
        rw [add_assoc, twice (f (J S)), add_zero]
  · -- Die Faser ist leer, es ist nichts zu zeigen.
    exact ⟨0, fun x hx => (hS ⟨x, hx⟩).elim⟩

end Gruppen2048.Binary.Third
