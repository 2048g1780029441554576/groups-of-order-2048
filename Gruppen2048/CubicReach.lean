module

public import Gruppen2048.CubicAtMost

/-!
# Erreichbarkeit von Unterräumen als Bilder

Jeder Unterraum der Dimension höchstens `k` ist das Bild einer linearen
Abbildung `Vec k → V`. Außerdem ändert das Nachschalten einer injektiven
Abbildung `f` ein `f`-stabiles Bild nicht.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {k : ℕ}

/-- Jeder Unterraum der Dimension höchstens `k` ist das Bild einer linearen
Abbildung `Vec k → V`. -/
theorem reach (E : Submodule F V) (h : Module.finrank F E ≤ k) :
    ∃ X : Vec k →ₗ[F] V, LinearMap.range X = E := by
  have hV : Finite V := finite_of_moduleFinite V
  have hE : Module.Finite F E := moduleFinite_of_finite E
  -- Koordinaten auf `E` bezüglich einer Basis.
  obtain ⟨b⟩ : Nonempty (E ≃ₗ[F] (Fin (Module.finrank F E) → F)) :=
    ⟨(Module.finBasis F E).equivFun⟩
  -- Projektion auf die ersten Koordinaten.
  let P : Vec k →ₗ[F] (Fin (Module.finrank F E) → F) :=
    { toFun := fun v i => v ⟨i.val, lt_of_lt_of_le i.isLt h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨E.subtype.comp (b.symm.toLinearMap.comp P), ?_⟩
  apply Submodule.ext
  intro e
  constructor
  · intro hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    exact (b.symm (P v)).property
  · intro he
    -- Fortsetzung des Koordinatenvektors durch Null.
    let w : Vec k := fun i =>
      if hi : i.val < Module.finrank F E then b (⟨e, he⟩ : E) ⟨i.val, hi⟩ else 0
    have hw : P w = b (⟨e, he⟩ : E) := by
      funext i
      change (if hi : i.val < Module.finrank F E then
        b (⟨e, he⟩ : E) ⟨i.val, hi⟩ else 0) = b (⟨e, he⟩ : E) i
      exact dite_eq_left i.isLt
    have hs : b.symm (P w) = (⟨e, he⟩ : E) := by
      rw [hw, LinearEquiv.symm_apply_apply]
    refine LinearMap.mem_range.mpr ⟨w, ?_⟩
    change ((b.symm (P w) : E) : V) = e
    exact congrArg Subtype.val hs

/-- Ist `f` injektiv und das Bild von `X` stabil unter `f`, so haben `f ∘ X`
und `X` dasselbe Bild. -/
theorem range_comp_stable (f : V →ₗ[F] V) (hf : Function.Injective f)
    (X : Vec k →ₗ[F] V) (h : Stable f (LinearMap.range X)) :
    LinearMap.range (f.comp X) = LinearMap.range X := by
  have hV : Finite V := finite_of_moduleFinite V
  -- Einschränkung von `f` auf das endliche Bild von `X`.
  let g : LinearMap.range X → LinearMap.range X :=
    fun y => ⟨f y.val, h y.val y.property⟩
  have hg : Function.Injective g := by
    intro a c hac
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val hac
  -- Auf einer endlichen Menge ist eine injektive Selbstabbildung surjektiv.
  have hs : Function.Surjective g := Finite.injective_iff_surjective.mp hg
  apply Submodule.ext
  intro y
  constructor
  · intro hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    change f (X v) ∈ LinearMap.range X
    exact h (X v) (LinearMap.mem_range.mpr ⟨v, rfl⟩)
  · intro hy
    obtain ⟨z, hz⟩ := hs ⟨y, hy⟩
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp z.property
    refine LinearMap.mem_range.mpr ⟨v, ?_⟩
    change f (X v) = y
    rw [hv]
    exact congrArg Subtype.val hz

end Gruppen2048.Binary.Third.Interval
