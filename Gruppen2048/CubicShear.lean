module

public import Gruppen2048.CubicExtension
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose

/-! Scherungen des abelschen Kerns einer dreistufigen Erweiterung.
Die Automorphismen des Kerns, die die letzte Schicht punktweise festhalten und
auf der mittleren Schicht trivial wirken, sind genau die Abbildungen
`a ↦ a + inc (U (proj a))` mit einer linearen Abbildung `U`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {e h : ℕ}

/-- Über dem Körper mit zwei Elementen ist jede additive Abbildung linear. -/
theorem linear_of_additive (g : Vec e → Vec h)
    (hg : ∀ x y, g (x + y) = g x + g y) :
    ∃ U : Vec e →ₗ[F] Vec h, ∀ x, U x = g x := by
  have h0 : g 0 = 0 := by
    have q := hg 0 0
    rw [add_zero, twice] at q
    exact q
  have hs : ∀ (c : F) (x : Vec e), g (c • x) = c • g x := by
    intro c x
    rcases scalar_cases c with rfl | rfl
    · rw [zero_smul, zero_smul, h0]
    · rw [one_smul, one_smul]
  exact ⟨{ toFun := g, map_add' := hg, map_smul' := hs }, fun _ => rfl⟩

/-- Jeder Automorphismus des Kerns, der die letzte Schicht punktweise und die
mittlere Schicht als Quotienten festhält, ist eine Scherung. -/
theorem shear_exists (L : Layers M e h) (f : M ≃+ M)
    (hi : ∀ z, f (L.inc z) = L.inc z) (hp : ∀ a, L.proj (f a) = L.proj a) :
    ∃ U : Vec e →ₗ[F] Vec h, ∀ a, f a = a + L.inc (U (L.proj a)) := by
  -- Die Differenz `f a - a` liegt im Bild der letzten Schicht.
  have hex : ∀ a, ∃ z, L.inc z = f a - a := fun a =>
    (L.exact (f a - a)).mp (by rw [map_sub, hp, sub_self])
  choose D hD using hex
  have hadd : ∀ a b, D (a + b) = D a + D b := by
    intro a b
    apply L.inj
    simp only [map_add, hD]
    abel
  have hinc : ∀ z, D (L.inc z) = 0 := by
    intro z
    apply L.inj
    rw [hD, hi, sub_self, map_zero]
  -- Die Differenz hängt nur von der Projektion ab.
  have hwell : ∀ a b, L.proj a = L.proj b → D a = D b := by
    intro a b hab
    obtain ⟨z, hz⟩ := (L.exact (a - b)).mp (by rw [map_sub, hab, sub_self])
    have hdec : a = L.inc z + b := by
      rw [hz, sub_add_cancel]
    rw [hdec, hadd, hinc, zero_add]
  -- Ein mengentheoretischer Schnitt der Projektion.
  have hsurj : ∀ x, ∃ a, L.proj a = x := L.surj
  choose σ hσ using hsurj
  have hlin : ∀ x y, D (σ (x + y)) = D (σ x) + D (σ y) := by
    intro x y
    rw [← hadd]
    apply hwell
    simp only [map_add, hσ]
  obtain ⟨U, hU⟩ := linear_of_additive (fun x => D (σ x)) hlin
  have hU' : ∀ x, U x = D (σ x) := hU
  refine ⟨U, fun a => ?_⟩
  rw [hU', hwell (σ (L.proj a)) a (hσ (L.proj a)), hD]
  abel

/-- Jede lineare Abbildung von der mittleren in die letzte Schicht liefert eine
Scherung des Kerns, die beide Schichten festhält. -/
theorem shear_build (L : Layers M e h) (U : Vec e →ₗ[F] Vec h) :
    ∃ f : M ≃+ M, (∀ a, f a = a + L.inc (U (L.proj a))) ∧
      (∀ z, f (L.inc z) = L.inc z) ∧ (∀ a, L.proj (f a) = L.proj a) := by
  have hp : ∀ a, L.proj (a + L.inc (U (L.proj a))) = L.proj a := by
    intro a
    rw [map_add, L.proj_inc, add_zero]
  -- Die Scherung ist zu sich selbst invers.
  have hinv : ∀ a, (a + L.inc (U (L.proj a))) +
      L.inc (U (L.proj (a + L.inc (U (L.proj a))))) = a := by
    intro a
    rw [hp, add_assoc, L.inc_twice, add_zero]
  have hadd : ∀ a b, (a + b) + L.inc (U (L.proj (a + b))) =
      (a + L.inc (U (L.proj a))) + (b + L.inc (U (L.proj b))) := by
    intro a b
    simp only [map_add]
    abel
  refine ⟨{ toFun := fun a => a + L.inc (U (L.proj a))
            invFun := fun a => a + L.inc (U (L.proj a))
            left_inv := hinv
            right_inv := hinv
            map_add' := hadd }, fun _ => rfl, fun z => ?_, fun a => hp a⟩
  change L.inc z + L.inc (U (L.proj (L.inc z))) = L.inc z
  rw [L.proj_inc, map_zero, map_zero, add_zero]

end Gruppen2048.Binary.Third.Layers
