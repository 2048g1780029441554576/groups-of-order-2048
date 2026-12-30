module

public import Gruppen2048.PcSpaceLiftBits
public import Mathlib.LinearAlgebra.Span.Basic

/-! Das Bild einer linearen Abbildung wird von ihren Spalten erzeugt.
Die Erweiterung um eine Spalte vergrößert das Bild um deren Erzeugnis. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-! ## Zerlegung in Einheitsvektoren -/

/-- Im eigenen Block ist `liftUnit j s` der Einheitsvektor. -/
theorem liftUnit_same {d k : ℕ} (j : Fin k) (s : Fin d) :
    liftUnit j s j = unit s := by
  simp [liftUnit]

/-- In jedem anderen Block verschwindet `liftUnit j s`. -/
theorem liftUnit_ne {d k : ℕ} {i j : Fin k} (s : Fin d) (h : i ≠ j) :
    liftUnit j s i = 0 := by
  simp [liftUnit, h]

/-- Jede Familie von Vektoren ist die Summe ihrer Koordinaten mal Einheiten. -/
theorem liftUnit_sum {d k : ℕ} (v : Fin k → Vec d) :
    ∑ j : Fin k, ∑ s : Fin d, v j s • liftUnit j s = v := by
  have hu : ∀ x : Vec d, ∑ s : Fin d, x s • unit s = x := by
    intro x
    first
      | exact vec_units x
      | (funext t
         simp [Finset.sum_apply, unit])
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · -- Der Block `i` liefert genau `v i`.
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) (hu (v i))
    intro s _
    simp only [Pi.smul_apply, liftUnit_same]
  · -- Alle anderen Blöcke tragen nichts bei.
    intro j _ hj
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro s _
    simp only [Pi.smul_apply, liftUnit_ne s hj.symm, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-! ## Das Bild als Spaltenraum -/

/-- Das Bild von `L` wird von den Bildern der Einheiten erzeugt. -/
theorem column_span {d k : ℕ} {W : Type} [AddCommGroup W] [Module F W]
    (L : (Fin k → Vec d) →ₗ[F] W) :
    LinearMap.range L =
      Submodule.span F {w | ∃ (j : Fin k) (s : Fin d), L (liftUnit j s) = w} := by
  apply le_antisymm
  · intro w hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    rw [← liftUnit_sum v, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, s, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨j, s, rfl⟩
    exact LinearMap.mem_range.mpr ⟨liftUnit j s, rfl⟩

/-! ## Erweiterung um eine Spalte -/

/-- Auswertung der erweiterten Abbildung auf einem Paar. -/
theorem liftEnlarged_pair {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (L : V →ₗ[F] W) (w : W) (v : V) (t : F) :
    liftEnlarged L w (v, t) = L v + t • w := by
  first
    | rfl
    | exact liftEnlarged_apply L w v t

/-- Das Bild der erweiterten Abbildung ist die Summe aus dem Bild von `L`
und dem Erzeugnis der neuen Spalte. -/
theorem enlarged_range {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (L : V →ₗ[F] W) (w : W) :
    LinearMap.range (liftEnlarged L w) =
      LinearMap.range L ⊔ Submodule.span F {w} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨⟨v, t⟩, rfl⟩ := LinearMap.mem_range.mp hx
    rw [liftEnlarged_pair]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨v, rfl⟩))
      (Submodule.mem_sup_right
        (Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton w))))
  · refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · -- Letzte Koordinate null liefert das Bild von `L`.
      intro x hx
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
      exact LinearMap.mem_range.mpr
        ⟨(v, 0), by rw [liftEnlarged_pair, zero_smul, add_zero]⟩
    · -- Das Paar `(0, 1)` liefert die neue Spalte.
      exact LinearMap.mem_range.mpr
        ⟨(0, 1), by rw [liftEnlarged_pair, map_zero, one_smul, zero_add]⟩

/-- Nachschalten einer linearen Abbildung vertauscht mit der Erweiterung. -/
theorem enlarged_postcomp {V W X : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
    (J : W →ₗ[F] X) (L : V →ₗ[F] W) (w : W) :
    J.comp (liftEnlarged L w) = liftEnlarged (J.comp L) (J w) := by
  apply LinearMap.ext
  rintro ⟨v, t⟩
  rw [LinearMap.comp_apply, liftEnlarged_pair, liftEnlarged_pair,
    LinearMap.comp_apply, map_add, map_smul]

end Gruppen2048.Binary.Space
