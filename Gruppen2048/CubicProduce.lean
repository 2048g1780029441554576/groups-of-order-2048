module

public import Gruppen2048.CubicShape

/-!
# Von einem Schnitt zur konstruierten Gruppe

Gegeben seien eine Gruppe `G`, eine multiplikative Abbildung `j : M → G` und
Vertreter `r : Vec d → G`, deren Wirkung auf `M` durch `B` und deren Produkte
durch `t` beschrieben werden. Ist `(x, a) ↦ j a * r x` bijektiv, so ist `t` ein
normierter Kozykel, und `G` ist isomorph zur zugehörigen Gruppe `Model u`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {G M : Type} [Group G] [AddCommGroup M] {d e h : ℕ}

/-! ## Vorbereitungen -/

/-- Eine Abbildung, die Summen in Produkte überführt, bildet null auf eins ab. -/
theorem section_zero (j : M → G) (hj : ∀ a b, j (a + b) = j a * j b) :
    j 0 = 1 := by
  have hz := hj 0 0
  rw [add_zero] at hz
  exact mul_left_cancel (hz.symm.trans (mul_one (j 0)).symm)

omit [AddCommGroup M] in
/-- Aus der Eindeutigkeit der Zerlegung folgt die Injektivität von `j`. -/
theorem section_injective (j : M → G) (r : Vec d → G)
    (hinj : Function.Injective (fun p : Vec d × M => j p.2 * r p.1)) :
    Function.Injective j := by
  intro a b hab
  have hp : ((0 : Vec d), a) = ((0 : Vec d), b) := by
    apply hinj
    change j a * r 0 = j b * r 0
    rw [hab]
  exact congrArg Prod.snd hp

/-- Die Abbildung `(x, a) ↦ j a * r x` überführt die Multiplikation der
Erweiterung in die Multiplikation von `G`. -/
theorem section_mul (L : Layers M e h) (B : ActionData d e h)
    (j : M → G) (r : Vec d → G) (t : Vec d → Vec d → M)
    (hj : ∀ a b, j (a + b) = j a * j b)
    (hconj : ∀ x a, r x * j a = j (a + L.inc (B x (L.proj a))) * r x)
    (hfac : ∀ x y, r x * r y = j (t x y) * r (x + y))
    (p q : Vec d × M) :
    j (L.extension B t p q).2 * r (L.extension B t p q).1 =
      (j p.2 * r p.1) * (j q.2 * r q.1) := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  change j (a + b + L.inc (B x (L.proj b)) + t x y) * r (x + y) =
    (j a * r x) * (j b * r y)
  calc
    j (a + b + L.inc (B x (L.proj b)) + t x y) * r (x + y)
        = j a * j (b + L.inc (B x (L.proj b))) * (j (t x y) * r (x + y)) := by
          rw [add_assoc a b (L.inc (B x (L.proj b))),
            hj (a + (b + L.inc (B x (L.proj b)))) (t x y),
            hj a (b + L.inc (B x (L.proj b))),
            mul_assoc (j a * j (b + L.inc (B x (L.proj b))))]
    _ = j a * j (b + L.inc (B x (L.proj b))) * (r x * r y) := by
          rw [hfac x y]
    _ = j a * (j (b + L.inc (B x (L.proj b))) * r x) * r y := by
          simp only [mul_assoc]
    _ = j a * (r x * j b) * r y := by
          rw [hconj x b]
    _ = (j a * r x) * (j b * r y) := by
          simp only [mul_assoc]

/-! ## Der normierte Kozykel -/

/-- Das Faktorensystem eines normierten Schnitts ist ein normierter Kozykel.
Die Kozykelbedingung folgt aus der Assoziativität von `G`. -/
theorem law_of_section (L : Layers M e h) (B : ActionData d e h)
    (j : M → G) (r : Vec d → G) (t : Vec d → Vec d → M)
    (hj : ∀ a b, j (a + b) = j a * j b) (h0 : r 0 = 1)
    (hconj : ∀ x a, r x * j a = j (a + L.inc (B x (L.proj a))) * r x)
    (hfac : ∀ x y, r x * r y = j (t x y) * r (x + y))
    (hinj : Function.Injective (fun p : Vec d × M => j p.2 * r p.1)) :
    L.Law B t := by
  have hm := section_mul L B j r t hj hconj hfac
  have hji : Function.Injective j := section_injective j r hinj
  have hj0 : j 0 = 1 := section_zero j hj
  refine ⟨?_, ?_, ?_⟩
  · -- Assoziativität wird entlang der injektiven Abbildung zurückgezogen.
    apply (extension_assoc_iff L B t).mp
    intro p q k
    apply hinj
    change j (L.extension B t (L.extension B t p q) k).2 *
        r (L.extension B t (L.extension B t p q) k).1 =
      j (L.extension B t p (L.extension B t q k)).2 *
        r (L.extension B t p (L.extension B t q k)).1
    rw [hm (L.extension B t p q) k, hm p q,
      hm p (L.extension B t q k), hm q k]
    exact mul_assoc _ _ _
  · -- Normierung im ersten Argument.
    intro x
    have hx := hfac 0 x
    rw [h0, one_mul, zero_add] at hx
    have hone : j (t 0 x) = 1 :=
      mul_right_cancel (hx.symm.trans (one_mul (r x)).symm)
    exact hji (hone.trans hj0.symm)
  · -- Normierung im zweiten Argument.
    intro x
    have hx := hfac x 0
    rw [h0, mul_one, add_zero] at hx
    have hone : j (t x 0) = 1 :=
      mul_right_cancel (hx.symm.trans (one_mul (r x)).symm)
    exact hji (hone.trans hj0.symm)

/-! ## Der Isomorphismus -/

/-- Eine Gruppe mit eindeutiger Zerlegung `j a * r x`, deren Wirkung durch `B`
und deren Faktorensystem durch `t` gegeben ist, ist isomorph zu der aus `t`
konstruierten Gruppe. -/
theorem model_of_section (L : Layers M e h) (B : ActionData d e h)
    (j : M → G) (r : Vec d → G) (t : Vec d → Vec d → M)
    (hj : ∀ a b, j (a + b) = j a * j b) (h0 : r 0 = 1)
    (hconj : ∀ x a, r x * j a = j (a + L.inc (B x (L.proj a))) * r x)
    (hfac : ∀ x y, r x * r y = j (t x y) * r (x + y))
    (hbij : Function.Bijective (fun p : Vec d × M => j p.2 * r p.1)) :
    ∃ u : L.Law B t, Nonempty (Model u ≃* G) := by
  have u : L.Law B t := law_of_section L B j r t hj h0 hconj hfac hbij.1
  refine ⟨u, ⟨{
    toEquiv := (Model.equiv u).trans (Equiv.ofBijective _ hbij)
    map_mul' := ?_ }⟩⟩
  intro g k
  change j (L.extension B t g.val k.val).2 * r (L.extension B t g.val k.val).1 =
    (j g.val.2 * r g.val.1) * (j k.val.2 * r k.val.1)
  exact section_mul L B j r t hj hconj hfac g.val k.val

end Gruppen2048.Binary.Third.Layers
