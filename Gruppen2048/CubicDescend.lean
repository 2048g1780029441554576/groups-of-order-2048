module

public import Gruppen2048.CubicExtension

/-! Abstieg einer biadditiven Wirkung auf die Quotientenschichten.
Eine in beiden Argumenten additive Abbildung `f : G → M → Vec h`, die auf
den Kernen von `p` und `q` verschwindet, faktorisiert durch eine
bilineare Abbildung `Vec d → Vec e → Vec h`. Die Konstruktion benutzt
nichtkonstruktiv gewählte Urbilder; das Ergebnis hängt nicht von der
Wahl ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

/-- Über dem Körper mit zwei Elementen ist jede Abbildung, die die Null
erhält, bereits mit Skalaren verträglich. -/
theorem descend_smul {V W : Type} [AddCommMonoid V] [Module F V]
    [AddCommMonoid W] [Module F W] (g : V → W) (hz : g 0 = 0)
    (c : F) (v : V) : g (c • v) = c • g v := by
  rcases scalar_cases c with hc | hc
  · rw [hc, zero_smul, zero_smul, hz]
  · rw [hc, one_smul, one_smul]

/-- Additive Abbildungen zwischen binären Räumen sind linear. -/
theorem descend_linear {V W : Type} [AddCommMonoid V] [Module F V]
    [AddCommMonoid W] [Module F W] (g : V → W) (hz : g 0 = 0)
    (ha : ∀ x y, g (x + y) = g x + g y) :
    ∃ L : V →ₗ[F] W, ∀ v, L v = g v :=
  ⟨{ toFun := g
     map_add' := ha
     map_smul' := by
       intro c v
       rw [RingHom.id_apply]
       exact descend_smul g hz c v }, fun _ => rfl⟩

/-- Eine biadditive Abbildung, die auf den Kernen von `p` und `q`
verschwindet, steigt zu einer bilinearen Wirkung ab. -/
theorem descend_action {G M : Type} [Group G] [AddCommGroup M] {d e h : ℕ}
    (p : G → Vec d) (q : M →+ Vec e)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hm : ∀ x y, p (x*y) = p x + p y)
    (f : G → M → Vec h)
    (hl : ∀ x y a, f (x*y) a = f x a + f y a)
    (hr : ∀ x a b, f x (a+b) = f x a + f x b)
    (h0 : ∀ x a, p x = 0 → f x a = 0)
    (h1 : ∀ x a, q a = 0 → f x a = 0) :
    ∃ B : ActionData d e h, ∀ x a, B (p x) (q a) = f x a := by
  -- Im ersten Argument hängt `f` nur vom Bild unter `p` ab.
  have hfp : ∀ x y a, p x = p y → f x a = f y a := by
    intro x y a hxy
    have hz : p (x * y⁻¹) = 0 := by
      have ht := hm (x * y⁻¹) y
      rw [inv_mul_cancel_right, hxy] at ht
      exact add_right_cancel (ht.symm.trans (zero_add (p y)).symm)
    calc
      f x a = f (x * y⁻¹ * y) a := by rw [inv_mul_cancel_right]
      _ = f (x * y⁻¹) a + f y a := hl _ _ _
      _ = f y a := by rw [h0 _ _ hz, zero_add]
  -- Im zweiten Argument hängt `f` nur vom Bild unter `q` ab.
  have hfq : ∀ x a b, q a = q b → f x a = f x b := by
    intro x a b hab
    have hz : q (a - b) = 0 := by
      rw [map_sub q a b, hab, sub_self]
    calc
      f x a = f x (a - b + b) := by rw [sub_add_cancel]
      _ = f x (a - b) + f x b := hr _ _ _
      _ = f x b := by rw [h1 _ _ hz, zero_add]
  -- Wahl von Urbildern in beiden Argumenten.
  obtain ⟨sp, hsp⟩ : ∃ s : Vec d → G, ∀ u, p (s u) = u :=
    ⟨Function.surjInv hp, Function.surjInv_eq hp⟩
  obtain ⟨sq, hsq⟩ : ∃ s : Vec e → M, ∀ v, q (s v) = v :=
    ⟨Function.surjInv hq, Function.surjInv_eq hq⟩
  -- Für festes erstes Argument entsteht eine lineare Abbildung.
  have hrow : ∀ u : Vec d, ∃ L : Vec e →ₗ[F] Vec h,
      ∀ v, L v = f (sp u) (sq v) := by
    intro u
    have hz : f (sp u) (sq 0) = 0 := h1 _ _ (hsq 0)
    have ha : ∀ v w, f (sp u) (sq (v + w)) =
        f (sp u) (sq v) + f (sp u) (sq w) := by
      intro v w
      have hs : q (sq (v + w)) = q (sq v + sq w) := by
        rw [map_add q (sq v) (sq w), hsq, hsq, hsq]
      exact (hfq (sp u) (sq (v + w)) (sq v + sq w) hs).trans (hr _ _ _)
    exact descend_linear (fun v => f (sp u) (sq v)) hz ha
  obtain ⟨L, hL⟩ : ∃ L : Vec d → (Vec e →ₗ[F] Vec h),
      ∀ u v, L u v = f (sp u) (sq v) :=
    ⟨fun u => Classical.choose (hrow u),
      fun u => Classical.choose_spec (hrow u)⟩
  -- Die Zeilen hängen additiv vom ersten Argument ab.
  have hLz : L 0 = 0 := by
    refine LinearMap.ext fun v => ?_
    rw [hL, LinearMap.zero_apply]
    exact h0 _ _ (hsp 0)
  have hLa : ∀ u v, L (u + v) = L u + L v := by
    intro u v
    refine LinearMap.ext fun w => ?_
    have hs : p (sp (u + v)) = p (sp u * sp v) := by
      rw [hm (sp u) (sp v), hsp, hsp, hsp]
    rw [LinearMap.add_apply, hL, hL, hL]
    exact (hfp (sp (u + v)) (sp u * sp v) (sq w) hs).trans (hl _ _ _)
  obtain ⟨B, hB⟩ := descend_linear L hLz hLa
  -- Die Unabhängigkeit von den Urbildern liefert die gesuchte Gleichung.
  refine ⟨B, fun x a => ?_⟩
  rw [hB, hL]
  exact (hfp (sp (p x)) x (sq (q a)) (hsp (p x))).trans
    (hfq x (sq (q a)) a (hsq (q a)))

/-- Die abgestiegene Wirkung ist durch ihre Werte auf den Bildern von
`p` und `q` eindeutig bestimmt. -/
theorem descend_action_unique {G M : Type} {d e h : ℕ}
    (p : G → Vec d) (q : M → Vec e)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (B C : ActionData d e h)
    (hBC : ∀ x a, B (p x) (q a) = C (p x) (q a)) : B = C := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := hp u
  obtain ⟨a, rfl⟩ := hq v
  exact hBC x a

end Gruppen2048.Binary.Third
