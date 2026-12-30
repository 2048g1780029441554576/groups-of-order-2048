module

public import Gruppen2048.CubicShape

/-! Punktweise Gestalt der Isomorphismen zwischen zwei konstruierten Gruppen.
Ein Isomorphismus, der auf den abelschen Kernen durch `f` gegeben ist, hat die
Form `(x, m) ↦ (P x, f m + w x)` mit einer linearen Bijektion `P`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

/-! ## Die beiden Bestandteile eines Isomorphismus -/

/-- Die erste Koordinate des Bildes der Standardhebung von `x`. -/
def isoBase (a : Model u ≃* Model v) (x : Vec d) : Vec d :=
  (a (lift u x)).val.1

/-- Die zweite Koordinate des Bildes der Standardhebung von `x`. -/
def isoShift (a : Model u ≃* Model v) (x : Vec d) : N :=
  (a (lift u x)).val.2

/-- Die Grundabbildung erhält die Null. -/
theorem isoBase_zero (a : Model u ≃* Model v) : isoBase a 0 = 0 :=
  congrArg (fun k : Model v => k.val.1) (map_one a)

/-- Die Verschiebung ist normiert. -/
theorem isoShift_zero (a : Model u ≃* Model v) : isoShift a 0 = 0 :=
  congrArg (fun k : Model v => k.val.2) (map_one a)

/-- Die Grundabbildung ist mit den Skalaren aus `F` verträglich. -/
theorem isoBase_smul (a : Model u ≃* Model v) (c : F) (x : Vec d) :
    isoBase a (c • x) = c • isoBase a x := by
  rcases scalar_cases c with rfl | rfl
  · rw [zero_smul, zero_smul, isoBase_zero]
  · rw [one_smul, one_smul]

/-! ## Die Punktformel -/

/-- Die Werte eines Isomorphismus, der auf dem Kern durch `f` gegeben ist. -/
theorem iso_val (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) (g : Model u) :
    (a g).val = (isoBase a g.val.1, f g.val.2 + isoShift a g.val.1) := by
  -- Zerlegung in Kernanteil und Standardhebung
  have hg : a g = kernelElt v (f g.val.2) * a (lift u g.val.1) := by
    rw [← hk, ← map_mul a, decompose u g]
  rw [hg]
  exact kernel_times v (f g.val.2) (a (lift u g.val.1))

/-! ## Linearität und Bijektivität der Grundabbildung -/

/-- Die Grundabbildung ist additiv. -/
theorem isoBase_add (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) (x y : Vec d) :
    isoBase a (x + y) = isoBase a x + isoBase a y := by
  -- Das Produkt der Hebungen liegt über `x + y`.
  have h1 := congrArg Prod.fst (iso_val a f hk (lift u x * lift u y))
  -- Die erste Koordinate eines Produkts ist die Summe der ersten Koordinaten.
  have h2 : (a (lift u x * lift u y)).val.1 = isoBase a x + isoBase a y :=
    congrArg (fun k : Model v => k.val.1) (map_mul a (lift u x) (lift u y))
  exact h1.symm.trans h2

/-- Die Grundabbildung ist surjektiv, weil `a` surjektiv ist. -/
theorem isoBase_surjective (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) :
    Function.Surjective (isoBase a) := by
  intro y
  obtain ⟨g, hg⟩ := a.surjective (lift v y)
  have h1 := congrArg Prod.fst (iso_val a f hk g)
  rw [hg] at h1
  exact ⟨g.val.1, h1.symm⟩

/-- Da `Vec d` endlich ist, ist die Grundabbildung auch injektiv. -/
theorem isoBase_injective (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) :
    Function.Injective (isoBase a) :=
  Finite.injective_iff_surjective.mpr (isoBase_surjective a f hk)

/-- Die Grundabbildung als lineare Bijektion. -/
noncomputable def isoEquiv (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) : Vec d ≃ₗ[F] Vec d where
  toFun := isoBase a
  map_add' := fun x y => isoBase_add a f hk x y
  map_smul' := fun c x => isoBase_smul a c x
  invFun := Function.surjInv (isoBase_surjective a f hk)
  left_inv := Function.leftInverse_surjInv
    ⟨isoBase_injective a f hk, isoBase_surjective a f hk⟩
  right_inv := Function.rightInverse_surjInv (isoBase_surjective a f hk)

/-- Die lineare Bijektion hat die Werte der Grundabbildung. -/
theorem isoEquiv_apply (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) (x : Vec d) :
    isoEquiv a f hk x = isoBase a x := rfl

/-! ## Das Hauptergebnis -/

/-- Jeder Isomorphismus, der auf dem Kern durch `f` gegeben ist, hat die Form
`(x, m) ↦ (P x, f m + w x)` mit einer linearen Bijektion `P`. -/
theorem iso_point (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) :
    ∃ (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N),
      ∀ g : Model u, (a g).val = (P g.val.1, f g.val.2 + w g.val.1) := by
  refine ⟨isoEquiv a f hk, isoShift a, ?_⟩
  intro g
  rw [isoEquiv_apply]
  exact iso_val a f hk g

end Gruppen2048.Binary.Third.Layers.Model
