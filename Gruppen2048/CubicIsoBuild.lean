module

public import Gruppen2048.CubicShape
public import Mathlib.Tactic.Abel

/-! Konstruktion von Isomorphismen zwischen dreistufigen Modellen.
Aus einer linearen Bijektion der Quotienten, einem Isomorphismus der abelschen
Kerne und einer Korrekturfunktion `w` entsteht ein Gruppenisomorphismus, sobald
die Wirkungen und die Kozykel passend verträglich sind. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

/-- Die Abbildung `(x, a) ↦ (P x, f a + w x)` ist mit den Multiplikationen auf
den Paaren verträglich. Die Kozykelbedingung wird hierfür nicht benötigt. -/
theorem build_mul (P : Vec d ≃ₗ[F] Vec d) (f : M ≃+ N) (w : Vec d → N)
    (hc : ∀ (x : Vec d) (b : M),
      f (L.inc (B x (L.proj b))) = K.inc (C (P x) (K.proj (f b))))
    (hr : ∀ x y : Vec d,
      f (t x y) + w (x+y) =
        w x + w y + K.inc (C (P x) (K.proj (w y))) + r (P x) (P y))
    (p q : Vec d × M) :
    (P (L.extension B t p q).1,
        f (L.extension B t p q).2 + w (L.extension B t p q).1) =
      K.extension C r (P p.1, f p.2 + w p.1) (P q.1, f q.2 + w q.1) := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  apply Prod.ext
  · exact map_add P x y
  · change f (a + b + L.inc (B x (L.proj b)) + t x y) + w (x+y) =
      f a + w x + (f b + w y) + K.inc (C (P x) (K.proj (f b + w y))) +
        r (P x) (P y)
    -- Das Bild der Kernkomponente, zerlegt mit der Verträglichkeit `hc`.
    have h1 : f (a + b + L.inc (B x (L.proj b)) + t x y) =
        f a + f b + K.inc (C (P x) (K.proj (f b))) + f (t x y) := by
      rw [map_add f, map_add f, map_add f, hc]
    -- Die Wirkung ist additiv im Kernargument.
    have h2 : K.inc (C (P x) (K.proj (f b + w y))) =
        K.inc (C (P x) (K.proj (f b))) + K.inc (C (P x) (K.proj (w y))) := by
      rw [map_add K.proj, map_add (C (P x)), map_add K.inc]
    rw [h1, h2, add_assoc _ (f (t x y)) (w (x+y)), hr x y]
    abel

/-- Verträgliche Daten `P`, `f` und `w` liefern einen Isomorphismus der Modelle
mit der expliziten Formel `(x, a) ↦ (P x, f a + w x)`. Die Umkehrabbildung ist
`(y, c) ↦ (P⁻¹ y, f⁻¹ (c - w (P⁻¹ y)))`. -/
theorem iso_build (u : L.Law B t) (v : K.Law C r)
    (P : Vec d ≃ₗ[F] Vec d) (f : M ≃+ N) (w : Vec d → N)
    (hc : ∀ (x : Vec d) (b : M),
      f (L.inc (B x (L.proj b))) = K.inc (C (P x) (K.proj (f b))))
    (hr : ∀ x y : Vec d,
      f (t x y) + w (x+y) =
        w x + w y + K.inc (C (P x) (K.proj (w y))) + r (P x) (P y)) :
    ∃ a : Model u ≃* Model v,
      ∀ g : Model u, (a g).val = (P g.val.1, f g.val.2 + w g.val.1) := by
  let a : Model u ≃* Model v := {
    toFun := fun g => of v (P g.val.1, f g.val.2 + w g.val.1)
    invFun := fun g =>
      of u (P.symm g.val.1, f.symm (g.val.2 - w (P.symm g.val.1)))
    left_inv := by
      intro g
      apply val_injective
      apply Prod.ext
      · exact P.symm_apply_apply g.val.1
      · change f.symm (f g.val.2 + w g.val.1 - w (P.symm (P g.val.1))) = g.val.2
        rw [P.symm_apply_apply, add_sub_cancel_right, f.symm_apply_apply]
    right_inv := by
      intro g
      apply val_injective
      apply Prod.ext
      · exact P.apply_symm_apply g.val.1
      · change f (f.symm (g.val.2 - w (P.symm g.val.1))) + w (P.symm g.val.1) =
          g.val.2
        rw [f.apply_symm_apply, sub_add_cancel]
    map_mul' := by
      intro g k
      apply val_injective
      exact build_mul P f w hc hr g.val k.val }
  exact ⟨a, fun _ => rfl⟩

end Gruppen2048.Binary.Third.Layers.Model
