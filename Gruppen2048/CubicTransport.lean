module

public import Gruppen2048.CubicStandard

/-! Transport des abelschen Kerns: Zwei Schichtenmodelle mit verträglichen
Quadratabbildungen sind isomorph, und zwar verträglich mit den vorgegebenen
Isomorphismen auf Unter- und Faktorschicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {e h : ℕ}

/-- Variante von `standard_equiv`, bei der die Quadratabbildung nur bis auf
eine Gleichung vorgegeben ist. -/
theorem standard_equiv_of_square (K : Layers N e h) (S : Vec e →ₗ[F] Vec h)
    (hS : K.square = S) :
    ∃ f : Carrier S ≃+ N,
      (∀ z, f ((standardLayers S).inc z) = K.inc z) ∧
      (∀ a, K.proj (f a) = (standardLayers S).proj a) := by
  subst hS
  exact K.standard_equiv

/-- Umbenennung der beiden Schichten von `K` entlang von `Q` und `Z`.
Die neue Quadratabbildung ist die vorgegebene Abbildung `S`. -/
noncomputable def transportedLayers (K : Layers N e h) (S : Vec e →ₗ[F] Vec h)
    (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h)
    (hs : ∀ b, Z (S b) = K.square (Q b)) : Layers N e h where
  inc := K.inc.comp Z.toLinearMap.toAddMonoidHom
  proj := Q.symm.toLinearMap.toAddMonoidHom.comp K.proj
  inj := by
    intro a b hab
    have hab' : K.inc (Z a) = K.inc (Z b) := hab
    exact Z.injective (K.inj hab')
  surj := by
    intro b
    obtain ⟨a, ha⟩ := K.surj (Q b)
    refine ⟨a, ?_⟩
    change Q.symm (K.proj a) = b
    rw [ha, Q.symm_apply_apply]
  exact := by
    intro a
    change Q.symm (K.proj a) = 0 ↔ ∃ z, K.inc (Z z) = a
    constructor
    · intro ha
      have hp : K.proj a = 0 :=
        Q.symm.injective (ha.trans (map_zero Q.symm).symm)
      obtain ⟨z, hz⟩ := (K.exact a).mp hp
      refine ⟨Z.symm z, ?_⟩
      rw [Z.apply_symm_apply, hz]
    · rintro ⟨z, rfl⟩
      rw [K.proj_inc, map_zero]
  square := S
  dbl := by
    intro a
    change K.inc (Z (S (Q.symm (K.proj a)))) = a + a
    rw [hs, Q.apply_symm_apply, K.dbl]

/-- Verträgliche Quadratabbildungen liefern einen Isomorphismus der abelschen
Kerne, der auf den Schichten die Abbildungen `Z` und `Q` induziert. -/
theorem transport_kernel (L : Layers M e h) (K : Layers N e h)
    (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h)
    (hs : ∀ b, Z (L.square b) = K.square (Q b)) :
    ∃ f : M ≃+ N,
      (∀ z, f (L.inc z) = K.inc (Z z)) ∧
      (∀ b, K.proj (f b) = Q (L.proj b)) := by
  -- Beide Modelle werden mit demselben Standardmodell verglichen.
  obtain ⟨f, hfi, hfp⟩ := L.standard_equiv
  obtain ⟨g, hgi, hgp⟩ :=
    standard_equiv_of_square (transportedLayers K L.square Q Z hs) L.square rfl
  refine ⟨f.symm.trans g, ?_, ?_⟩
  · -- Verträglichkeit mit den Inklusionen
    intro z
    have h1 : f.symm (L.inc z) = (standardLayers L.square).inc z := by
      rw [← hfi z, f.symm_apply_apply]
    change g (f.symm (L.inc z)) = K.inc (Z z)
    rw [h1]
    exact hgi z
  · -- Verträglichkeit mit den Projektionen
    intro b
    have h2 : Q.symm (K.proj (g (f.symm b))) =
        (standardLayers L.square).proj (f.symm b) := hgp (f.symm b)
    have h3 : Q.symm (K.proj (g (f.symm b))) = L.proj b := by
      rw [h2, ← hfp (f.symm b), f.apply_symm_apply]
    change K.proj (g (f.symm b)) = Q (L.proj b)
    rw [← h3, Q.apply_symm_apply]

end Gruppen2048.Binary.Third.Layers
