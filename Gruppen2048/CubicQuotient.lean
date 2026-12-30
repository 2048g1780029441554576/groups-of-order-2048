module

public import Gruppen2048.CubicExtension

/-! Ein Isomorphismus der abelschen Kerne, der die unteren Schichten respektiert,
induziert einen linearen Isomorphismus der oberen Schichten. Dieser ist mit den
Projektionen und den Quadratabbildungen verträglich. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {e h : ℕ}

/-- Zwei Elemente haben genau dann dieselbe Projektion, wenn sie sich um ein
Element der unteren Schicht unterscheiden. -/
theorem proj_eq_iff_add_inc (L : Layers M e h) (a b : M) :
    L.proj a = L.proj b ↔ ∃ z, a = b + L.inc z := by
  constructor
  · intro hab
    have h0 : L.proj (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    obtain ⟨z, hz⟩ := (L.exact (a - b)).mp h0
    refine ⟨z, ?_⟩
    rw [hz, add_comm, sub_add_cancel]
  · rintro ⟨z, rfl⟩
    rw [map_add, L.proj_inc, add_zero]

/-- Die Projektion des Bildes hängt nur von der Projektion des Urbildes ab. -/
theorem proj_transport (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z))
    {a b : M} (hab : L.proj a = L.proj b) :
    K.proj (f a) = K.proj (f b) := by
  obtain ⟨z, hz⟩ := (L.proj_eq_iff_add_inc a b).mp hab
  rw [hz, map_add, hi, map_add, K.proj_inc, add_zero]

/-- Die Verträglichkeit auf der unteren Schicht gilt auch für die Umkehrabbildungen. -/
theorem symm_inc (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (z : Vec h) :
    f.symm (K.inc z) = L.inc (Z.symm z) := by
  apply f.injective
  rw [f.apply_symm_apply, hi, Z.apply_symm_apply]

/-- Die induzierte Abbildung der oberen Schichten, definiert durch Wahl von Urbildern. -/
noncomputable def quotientFun (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (b : Vec e) : Vec e :=
  K.proj (f (Function.surjInv L.surj b))

/-- Die induzierte Abbildung ist unabhängig von der Wahl der Urbilder. -/
theorem quotientFun_proj (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (a : M) :
    quotientFun L K f (L.proj a) = K.proj (f a) := by
  unfold quotientFun
  exact proj_transport L K f Z hi (Function.surjInv_eq L.surj (L.proj a))

theorem quotientFun_zero (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) :
    quotientFun L K f 0 = 0 := by
  have key := quotientFun_proj L K f Z hi 0
  simpa only [map_zero] using key

theorem quotientFun_add (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (x y : Vec e) :
    quotientFun L K f (x + y) = quotientFun L K f x + quotientFun L K f y := by
  obtain ⟨a, rfl⟩ := L.surj x
  obtain ⟨b, rfl⟩ := L.surj y
  rw [← map_add L.proj, quotientFun_proj L K f Z hi (a + b),
    quotientFun_proj L K f Z hi a, quotientFun_proj L K f Z hi b,
    map_add, map_add]

/-- Über dem Körper mit zwei Elementen folgt die Homogenität aus der Additivität. -/
theorem quotientFun_smul (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z))
    (c : F) (x : Vec e) :
    quotientFun L K f (c • x) = c • quotientFun L K f x := by
  rcases scalar_cases c with hc | hc
  · rw [hc, zero_smul, zero_smul]
    exact quotientFun_zero L K f Z hi
  · rw [hc, one_smul, one_smul]

/-- Die von der Umkehrabbildung induzierte Abbildung ist linksinvers. -/
theorem quotientFun_symm_apply (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (x : Vec e) :
    quotientFun K L f.symm (quotientFun L K f x) = x := by
  obtain ⟨a, rfl⟩ := L.surj x
  rw [quotientFun_proj L K f Z hi a,
    quotientFun_proj K L f.symm Z.symm (symm_inc L K f Z hi) (f a),
    f.symm_apply_apply]

/-- Die von der Umkehrabbildung induzierte Abbildung ist rechtsinvers. -/
theorem quotientFun_apply_symm (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (y : Vec e) :
    quotientFun L K f (quotientFun K L f.symm y) = y := by
  obtain ⟨b, rfl⟩ := K.surj y
  rw [quotientFun_proj K L f.symm Z.symm (symm_inc L K f Z hi) b,
    quotientFun_proj L K f Z hi (f.symm b),
    f.apply_symm_apply]

/-- Der induzierte lineare Isomorphismus der oberen Schichten. -/
noncomputable def quotientEquiv (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) :
    Vec e ≃ₗ[F] Vec e where
  toFun := quotientFun L K f
  map_add' := quotientFun_add L K f Z hi
  map_smul' := quotientFun_smul L K f Z hi
  invFun := quotientFun K L f.symm
  left_inv := quotientFun_symm_apply L K f Z hi
  right_inv := quotientFun_apply_symm L K f Z hi

/-- Verträglichkeit des induzierten Isomorphismus mit den Projektionen. -/
theorem quotientEquiv_proj (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (a : M) :
    quotientEquiv L K f Z hi (L.proj a) = K.proj (f a) :=
  quotientFun_proj L K f Z hi a

/-- Verträglichkeit des induzierten Isomorphismus mit den Quadratabbildungen. -/
theorem quotientEquiv_square (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (b : Vec e) :
    Z (L.square b) = K.square (quotientEquiv L K f Z hi b) := by
  obtain ⟨a, rfl⟩ := L.surj b
  apply K.inj
  rw [quotientEquiv_proj L K f Z hi a, ← hi (L.square (L.proj a)),
    L.dbl, K.dbl, map_add]

/-- Jeder schichttreue Isomorphismus der Kerne induziert einen linearen
Isomorphismus der oberen Schichten, der Projektion und Quadrat respektiert. -/
theorem quotient_equiv (L : Layers M e h) (K : Layers N e h) (f : M ≃+ N)
    (Z : Vec h ≃ₗ[F] Vec h) (hi : ∀ z, f (L.inc z) = K.inc (Z z)) :
    ∃ Q : Vec e ≃ₗ[F] Vec e,
      (∀ a, K.proj (f a) = Q (L.proj a)) ∧
      (∀ b, Z (L.square b) = K.square (Q b)) :=
  ⟨quotientEquiv L K f Z hi,
    fun a => (quotientEquiv_proj L K f Z hi a).symm,
    fun b => quotientEquiv_square L K f Z hi b⟩

end Gruppen2048.Binary.Third.Layers
