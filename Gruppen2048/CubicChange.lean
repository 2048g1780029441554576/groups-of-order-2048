module

public import Gruppen2048.CubicShape

/-!
# Wechsel des abelschen Kerns

Ein Isomorphismus `f : M ≃+ N` der abelschen Kerne, der mit den Inklusionen
und den Projektionen zweier Schichtungen `L` und `K` verträglich ist, erhält
die Quadratabbildung. Er überträgt normierte Kozykel von `K` nach `L`, und die
zugehörigen Gruppen sind durch eine Abbildung in expliziten Koordinaten
isomorph.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h}

/-! ## Schichten -/

/-- Verträgliche Schichtungen haben dieselbe Quadratabbildung. -/
theorem square_eq_of_equiv (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a) :
    L.square = K.square := by
  apply LinearMap.ext
  intro w
  obtain ⟨a, rfl⟩ := L.surj w
  apply K.inj
  have hl : K.inc (L.square (L.proj a)) = f a + f a := by
    rw [← hi, L.dbl, map_add]
  have hk : K.inc (K.square (L.proj a)) = f a + f a := by
    rw [← hp, K.dbl]
  exact hl.trans hk.symm

/-- Die Projektionen sind auch mit der Umkehrabbildung verträglich. -/
theorem proj_symm_of_equiv (f : M ≃+ N)
    (hp : ∀ a, K.proj (f a) = L.proj a) (n : N) :
    L.proj (f.symm n) = K.proj n := by
  rw [← hp, f.apply_symm_apply]

/-- Die Inklusionen sind auch mit der Umkehrabbildung verträglich. -/
theorem symm_inc_of_equiv (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (z : Vec h) :
    f.symm (K.inc z) = L.inc z := by
  rw [← hi, f.symm_apply_apply]

/-! ## Normierte Kozykel -/

variable {B : ActionData d e h} {t : Vec d → Vec d → N}

/-- Ein normierter Kozykel zu `K` liefert durch Zurückziehen entlang `f`
einen normierten Kozykel zu `L`. -/
theorem law_of_equiv (u : K.Law B t) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a) :
    L.Law B (fun x y => f.symm (t x y)) where
  cocycle := by
    intro x y z
    -- Wegen der Injektivität von `f` genügt die Gleichung in `N`.
    apply f.injective
    have hc : t x y + t (x + y) z - t x (y + z) - t y z =
        K.inc (B x (K.proj (t y z))) := u.cocycle x y z
    have hq : L.proj (f.symm (t y z)) = K.proj (t y z) :=
      proj_symm_of_equiv f hp (t y z)
    change f (f.symm (t x y) + f.symm (t (x + y) z) - f.symm (t x (y + z)) -
        f.symm (t y z)) = f (L.inc (B x (L.proj (f.symm (t y z)))))
    rw [hq, hi]
    simp only [map_sub, map_add, AddEquiv.apply_symm_apply]
    exact hc
  left := by
    intro x
    rw [u.left, map_zero]
  right := by
    intro x
    rw [u.right, map_zero]

/-- Der zurückgezogene Kozykel liegt über derselben Familie. -/
theorem over_of_equiv {s : Family d e} {u : K.Law B t} (hu : Over u s)
    (f : M ≃+ N) (hp : ∀ a, K.proj (f a) = L.proj a)
    (v : L.Law B (fun x y => f.symm (t x y))) : Over v s := by
  intro x y
  change L.proj (f.symm (t x y)) = cross s x y
  exact (proj_symm_of_equiv f hp (t x y)).trans (hu x y)

/-! ## Der Gruppenisomorphismus -/

/-- Der Isomorphismus der Gruppen in Koordinaten: `(x, a)` wird auf
`(x, f a)` abgebildet. -/
def Model.kernelEquiv (u : K.Law B t) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a)
    (v : L.Law B (fun x y => f.symm (t x y))) : Model v ≃* Model u where
  toFun g := Model.of u (g.val.1, f g.val.2)
  invFun g := Model.of v (g.val.1, f.symm g.val.2)
  left_inv := by
    intro g
    apply Model.val_injective
    exact Prod.ext rfl (f.symm_apply_apply g.val.2)
  right_inv := by
    intro g
    apply Model.val_injective
    exact Prod.ext rfl (f.apply_symm_apply g.val.2)
  map_mul' := by
    intro g k
    apply Model.val_injective
    apply Prod.ext
    · rfl
    · change f (g.val.2 + k.val.2 + L.inc (B g.val.1 (L.proj k.val.2)) +
          f.symm (t g.val.1 k.val.1)) =
        f g.val.2 + f k.val.2 + K.inc (B g.val.1 (K.proj (f k.val.2))) +
          t g.val.1 k.val.1
      simp only [map_add, hi, hp, AddEquiv.apply_symm_apply]

/-- Die Koordinaten des Bildes unter dem Isomorphismus. -/
theorem Model.kernelEquiv_val (u : K.Law B t) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a)
    (v : L.Law B (fun x y => f.symm (t x y))) (g : Model v) :
    (Model.kernelEquiv u f hi hp v g).val = (g.val.1, f g.val.2) := rfl

/-- Auf dem abelschen Kern ist der Isomorphismus durch `f` gegeben. -/
theorem Model.kernelEquiv_kernelElt (u : K.Law B t) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a)
    (v : L.Law B (fun x y => f.symm (t x y))) (a : M) :
    Model.kernelEquiv u f hi hp v (Model.kernelElt v a) =
      Model.kernelElt u (f a) := rfl

/-- Auf der letzten Schicht ist der Isomorphismus die Identität. -/
theorem Model.kernelEquiv_lastElt (u : K.Law B t) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a)
    (v : L.Law B (fun x y => f.symm (t x y))) (z : Vec h) :
    Model.kernelEquiv u f hi hp v (Model.lastElt v z) = Model.lastElt u z := by
  apply Model.val_injective
  exact Prod.ext rfl (hi z)

/-- Der Isomorphismus ist mit den Projektionen auf die zweistufige Gruppe
verträglich. -/
theorem Model.down_kernelEquiv {s : Family d e} (u : K.Law B t)
    (hu : Over u s) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a)
    (v : L.Law B (fun x y => f.symm (t x y))) (hv : Over v s) (g : Model v) :
    Model.down u hu (Model.kernelEquiv u f hi hp v g) = Model.down v hv g := by
  change (K.proj (f g.val.2), g.val.1) = (L.proj g.val.2, g.val.1)
  rw [hp]

/-! ## Hauptsatz -/

/-- Übertragung eines Modells entlang eines Wechsels des abelschen Kerns:
Der zurückgezogene Kozykel ist normiert, liegt über derselben Familie und
bestimmt eine isomorphe Gruppe. -/
theorem change_layers (L : Layers M e h) (K : Layers N e h)
    (B : ActionData d e h) (t : Vec d → Vec d → N) (u : K.Law B t)
    {s : Family d e} (hu : Over u s) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc z) (hp : ∀ a, K.proj (f a) = L.proj a) :
    ∃ v : L.Law B (fun x y => f.symm (t x y)),
      Over v s ∧ Nonempty (Model v ≃* Model u) := by
  have v : L.Law B (fun x y => f.symm (t x y)) := law_of_equiv u f hi hp
  exact ⟨v, over_of_equiv hu f hp v, ⟨Model.kernelEquiv u f hi hp v⟩⟩

end Gruppen2048.Binary.Third.Layers
