module

public import Gruppen2048.CubicInterval
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Gerahmte invariante Unterräume

Ein invarianter Unterraum der Dimension `k` zusammen mit einer Basis ist
dasselbe wie eine injektive lineare Abbildung `Vec k → V` mit invariantem Bild.
Daraus folgt eine Zählformel: Die Anzahl solcher Abbildungen ist die Anzahl der
invarianten Unterräume mal der Ordnung der linearen Gruppe `First k`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Invariante Unterräume der Dimension `k` mit gewählter Rahmung. -/
abbrev Frames (f : V →ₗ[F] V) (k : ℕ) :=
  Σ E : Planes f k, (Vec k ≃ₗ[F] E.val)

/-- Injektive lineare Abbildungen mit invariantem Bild. -/
abbrev Based (f : V →ₗ[F] V) (k : ℕ) :=
  {X : Vec k →ₗ[F] V // Function.Injective X ∧ Stable f (LinearMap.range X)}

/-- Der Standardraum `Vec k` hat die Dimension `k`. -/
theorem finrank_vec_frames (k : ℕ) : Module.finrank F (Vec k) = k := by
  exact Module.finrank_fin_fun F

/-! ### Zählung der Rahmungen -/

/-- Jeder invariante Unterraum der Dimension `k` besitzt eine Rahmung. -/
theorem frame_exists [Module.Finite F V] (f : V →ₗ[F] V) (k : ℕ)
    (E : Planes f k) : Nonempty (Vec k ≃ₗ[F] E.val) := by
  have hE : Module.finrank F E.val = k := E.property.2
  have h : Module.finrank F (Vec k) = Module.finrank F E.val :=
    (finrank_vec_frames k).trans hE.symm
  exact ⟨LinearEquiv.ofFinrankEq _ _ h⟩

/-- Eine feste Rahmung `b` identifiziert alle Rahmungen mit `First k`. -/
def frameTorsor {W : Type} [AddCommGroup W] [Module F W] {k : ℕ}
    (b : Vec k ≃ₗ[F] W) : (Vec k ≃ₗ[F] W) ≃ First k where
  toFun e := e.trans b.symm
  invFun A := A.trans b
  left_inv e := LinearEquiv.ext fun x => b.apply_symm_apply (e x)
  right_inv A := LinearEquiv.ext fun x => b.symm_apply_apply (A x)

/-- Gerahmte Unterräume sind (nach Wahl von Rahmungen) Paare aus einem
Unterraum und einem Element von `First k`. -/
noncomputable def framesEquivProd [Module.Finite F V] (f : V →ₗ[F] V) (k : ℕ) :
    Frames f k ≃ Planes f k × First k :=
  (Equiv.sigmaCongrRight fun E : Planes f k =>
    frameTorsor (frame_exists f k E).some).trans
      (Equiv.sigmaEquivProd (Planes f k) (First k))

/-- Anzahl der gerahmten invarianten Unterräume. -/
theorem frames_card [Module.Finite F V] (f : V →ₗ[F] V) (k : ℕ) :
    Nat.card (Frames f k) = Nat.card (Planes f k) * Nat.card (First k) :=
  (Nat.card_congr (framesEquivProd f k)).trans (Nat.card_prod _ _)

/-! ### Rahmungen als injektive Abbildungen -/

section Maps

variable {f : V →ₗ[F] V} {k : ℕ}

/-- Die einer Rahmung zugeordnete lineare Abbildung nach `V`. -/
def frameMap (T : Frames f k) : Vec k →ₗ[F] V :=
  (Submodule.subtype T.1.val).comp (LinearEquiv.toLinearMap T.2)

theorem frameMap_apply (T : Frames f k) (x : Vec k) :
    frameMap T x = (T.2 x).val := rfl

theorem frameMap_injective (T : Frames f k) :
    Function.Injective (frameMap T) := by
  intro x y h
  have h' : (T.2 x).val = (T.2 y).val := h
  exact T.2.injective (Subtype.ext h')

/-- Das Bild der zugeordneten Abbildung ist der gerahmte Unterraum. -/
theorem range_frameMap (T : Frames f k) :
    LinearMap.range (frameMap T) = T.1.val := by
  apply Submodule.ext
  intro v
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hv
    rw [← hx]
    exact (T.2 x).property
  · intro hv
    exact LinearMap.mem_range.mpr
      ⟨T.2.symm ⟨v, hv⟩,
        congrArg Subtype.val (T.2.apply_symm_apply ⟨v, hv⟩)⟩

/-- Übergang von einer Rahmung zur injektiven Abbildung. -/
def toBased (T : Frames f k) : Based f k :=
  ⟨frameMap T, frameMap_injective T, by
    rw [range_frameMap T]
    exact T.1.property.1⟩

/-- Das Bild einer injektiven Abbildung hat die Dimension `k`. -/
theorem finrank_range_based (X : Based f k) :
    Module.finrank F (LinearMap.range X.val) = k :=
  (LinearEquiv.finrank_eq
    (LinearEquiv.ofInjective X.val X.property.1)).symm.trans
      (finrank_vec_frames k)

/-- Eine injektive Abbildung mit invariantem Bild rahmt ihr Bild. -/
noncomputable def ofBased (X : Based f k) : Frames f k :=
  ⟨⟨LinearMap.range X.val, X.property.2, finrank_range_based X⟩,
    LinearEquiv.ofInjective X.val X.property.1⟩

theorem toBased_ofBased (X : Based f k) : toBased (ofBased X) = X := by
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  rfl

/-- Unterraum und Rahmung sind durch die Abbildung nach `V` bestimmt. -/
theorem toBased_injective :
    Function.Injective (toBased (f := f) (k := k)) := by
  rintro ⟨E, e⟩ ⟨E', e'⟩ h
  have hm : frameMap (f := f) (k := k) ⟨E, e⟩ =
      frameMap (f := f) (k := k) ⟨E', e'⟩ := congrArg Subtype.val h
  -- Zuerst stimmen die Unterräume als Bilder überein.
  have hE : E = E' := by
    apply Subtype.ext
    have h1 : LinearMap.range (frameMap (f := f) (k := k) ⟨E, e⟩) = E.val :=
      range_frameMap (f := f) (k := k) ⟨E, e⟩
    have h2 : LinearMap.range (frameMap (f := f) (k := k) ⟨E', e'⟩) = E'.val :=
      range_frameMap (f := f) (k := k) ⟨E', e'⟩
    rw [hm] at h1
    exact h1.symm.trans h2
  subst hE
  -- Danach stimmen die Rahmungen punktweise überein.
  have he : e = e' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun hm x
  subst he
  rfl

theorem toBased_bijective :
    Function.Bijective (toBased (f := f) (k := k)) :=
  ⟨toBased_injective, fun X => ⟨ofBased X, toBased_ofBased X⟩⟩

end Maps

/-- Gerahmte invariante Unterräume entsprechen genau den injektiven
Abbildungen mit invariantem Bild. -/
noncomputable def framesEquivBased (f : V →ₗ[F] V) (k : ℕ) :
    Frames f k ≃ Based f k where
  toFun := toBased
  invFun := ofBased
  left_inv T := toBased_injective (toBased_ofBased (toBased T))
  right_inv X := toBased_ofBased X

/-- Anzahl der injektiven Abbildungen mit invariantem Bild. -/
theorem based_card [Module.Finite F V] (f : V →ₗ[F] V) (k : ℕ) :
    Nat.card (Based f k) = Nat.card (Planes f k) * Nat.card (First k) :=
  (Nat.card_congr (framesEquivBased f k).symm).trans (frames_card f k)

/-- Die Anzahl der invarianten Unterräume als Quotient. -/
theorem planes_card_eq_div [Module.Finite F V] (f : V →ₗ[F] V) (k : ℕ) :
    Nat.card (Planes f k) = Nat.card (Based f k) / Nat.card (First k) := by
  have hfin : Finite (First k) :=
    Finite.of_injective (fun A : First k => (A : Vec k → Vec k))
      DFunLike.coe_injective
  have hne : Nonempty (First k) := ⟨LinearEquiv.refl F (Vec k)⟩
  have hpos : 0 < Nat.card (First k) := Nat.card_pos
  rw [based_card f k, Nat.mul_div_cancel _ hpos]

/-! ### Die induzierte Wirkung auf den Koordinaten -/

section Action

variable {f : V →ₗ[F] V} {k : ℕ}

/-- Die Einschränkung von `f` auf das Bild von `X`, in Koordinaten. -/
noncomputable def basedMap (X : Based f k) : Vec k →ₗ[F] Vec k :=
  (LinearEquiv.toLinearMap
    (LinearEquiv.ofInjective X.val X.property.1).symm).comp
      (LinearMap.codRestrict (LinearMap.range X.val) (f.comp X.val)
        (fun x => X.property.2 (X.val x) (LinearMap.mem_range.mpr ⟨x, rfl⟩)))

theorem basedMap_spec (X : Based f k) (x : Vec k) :
    X.val (basedMap X x) = f (X.val x) := by
  have hmem : f (X.val x) ∈ LinearMap.range X.val :=
    X.property.2 (X.val x) (LinearMap.mem_range.mpr ⟨x, rfl⟩)
  have h1 : ∀ y : Vec k,
      (LinearEquiv.ofInjective X.val X.property.1 y).val = X.val y :=
    fun y => rfl
  have h2 : (LinearEquiv.ofInjective X.val X.property.1
      (basedMap X x)).val = f (X.val x) :=
    congrArg Subtype.val
      ((LinearEquiv.ofInjective X.val X.property.1).apply_symm_apply
        ⟨f (X.val x), hmem⟩)
  exact (h1 (basedMap X x)).symm.trans h2

/-- Ist `f` injektiv, so auch die induzierte Abbildung. -/
theorem basedMap_injective (hf : Function.Injective f) (X : Based f k) :
    Function.Injective (basedMap X) := by
  intro x y h
  have h' : X.val (basedMap X x) = X.val (basedMap X y) :=
    congrArg (fun z => X.val z) h
  have hfx : f (X.val x) = f (X.val y) :=
    (basedMap_spec X x).symm.trans (h'.trans (basedMap_spec X y))
  exact X.property.1 (hf hfx)

end Action

/-- Eine injektive Abbildung `f` wirkt auf jedem invarianten Bild durch genau
ein Element von `First k`. -/
theorem based_unique (f : V →ₗ[F] V) {k : ℕ} (hf : Function.Injective f)
    (X : Based f k) :
    ∃! A : First k, ∀ x, f (X.val x) = X.val (A x) := by
  have hB : Function.Injective (basedMap X) := basedMap_injective hf X
  -- Auf der endlichen Menge `Vec k` folgt Surjektivität aus Injektivität.
  have hS : Function.Surjective (basedMap X) :=
    Finite.injective_iff_surjective.mp hB
  refine ⟨LinearEquiv.ofBijective (basedMap X) ⟨hB, hS⟩, ?_, ?_⟩
  · intro x
    exact (basedMap_spec X x).symm
  · intro A hA
    have hA' : ∀ x, f (X.val x) = X.val (A x) := hA
    apply LinearEquiv.ext
    intro x
    apply X.property.1
    exact (hA' x).symm.trans (basedMap_spec X x).symm

end Gruppen2048.Binary.Third.Interval
