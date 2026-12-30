module

public import Gruppen2048.CubicShear
public import Mathlib.Algebra.Module.Equiv.Defs

/-! Vergleich von Isomorphismen zwischen zwei dreistufigen abelschen Kernen.
Zwei Isomorphismen `f g : M ≃+ N` mit denselben Wirkungen `Z` auf der letzten
und `Q` auf der mittleren Schicht unterscheiden sich genau um eine lineare
Abbildung `U` von der mittleren in die letzte Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}

/-- Zwei Isomorphismen der Kerne mit gleichen Wirkungen auf der letzten und der
mittleren Schicht unterscheiden sich um eine lineare Abbildung. -/
theorem kernel_difference (L : Layers M e h) (K : Layers N e h)
    (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h) (f g : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc (Z z))
    (hj : ∀ z, g (L.inc z) = K.inc (Z z))
    (hp : ∀ b, K.proj (f b) = Q (L.proj b))
    (hq : ∀ b, K.proj (g b) = Q (L.proj b)) :
    ∃ U : Vec e →ₗ[F] Vec h, ∀ b, g b = f b + K.inc (U (L.proj b)) := by
  -- Erst `g`, dann `f.symm`: Die letzte Schicht bleibt punktweise fest.
  have hinc : ∀ z, (g.trans f.symm) (L.inc z) = L.inc z := by
    intro z
    change f.symm (g (L.inc z)) = L.inc z
    rw [hj z, ← hi z, f.symm_apply_apply]
  -- Auf der mittleren Schicht ist die Verkettung trivial, da `Q` injektiv ist.
  have hproj : ∀ b, L.proj ((g.trans f.symm) b) = L.proj b := by
    intro b
    change L.proj (f.symm (g b)) = L.proj b
    apply Q.injective
    rw [← hp (f.symm (g b)), f.apply_symm_apply, hq b]
  obtain ⟨V, hV⟩ := shear_exists L (g.trans f.symm) hinc hproj
  -- Die gesuchte Abbildung entsteht durch Nachschalten von `Z`.
  refine ⟨Z.toLinearMap.comp V, fun b => ?_⟩
  have hb : f.symm (g b) = b + L.inc (V (L.proj b)) := hV b
  change g b = f b + K.inc (Z (V (L.proj b)))
  calc
    g b = f (f.symm (g b)) := (f.apply_symm_apply (g b)).symm
    _ = f (b + L.inc (V (L.proj b))) := by rw [hb]
    _ = f b + K.inc (Z (V (L.proj b))) := by rw [map_add, hi]

/-- Jede lineare Abbildung von der mittleren in die letzte Schicht verändert
einen gegebenen Isomorphismus der Kerne zu einem weiteren Isomorphismus mit
denselben Wirkungen auf beiden Schichten. -/
theorem kernel_variation (L : Layers M e h) (K : Layers N e h)
    (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h) (f : M ≃+ N)
    (hi : ∀ z, f (L.inc z) = K.inc (Z z))
    (hp : ∀ b, K.proj (f b) = Q (L.proj b))
    (U : Vec e →ₗ[F] Vec h) :
    ∃ g : M ≃+ N, (∀ z, g (L.inc z) = K.inc (Z z)) ∧
      (∀ b, K.proj (g b) = Q (L.proj b)) ∧
      ∀ b, g b = f b + K.inc (U (L.proj b)) := by
  -- Die Scherung auf `M` gehört zur mit `Z.symm` zurückgezogenen Abbildung.
  obtain ⟨s, hs, hsi, hsp⟩ := shear_build L (Z.symm.toLinearMap.comp U)
  refine ⟨s.trans f, fun z => ?_, fun b => ?_, fun b => ?_⟩
  · change f (s (L.inc z)) = K.inc (Z z)
    rw [hsi z, hi z]
  · change K.proj (f (s b)) = Q (L.proj b)
    rw [hp (s b), hsp b]
  · have hb : s b = b + L.inc (Z.symm (U (L.proj b))) := hs b
    change f (s b) = f b + K.inc (U (L.proj b))
    rw [hb, map_add, hi, Z.apply_symm_apply]

end Gruppen2048.Binary.Third.Layers
