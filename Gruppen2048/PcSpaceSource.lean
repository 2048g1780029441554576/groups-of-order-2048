module

public import Gruppen2048.PcSpaceDefs

/-!
# Basiswechsel im Definitionsraum

Zwei lineare Abbildungen mit demselben Bild unterscheiden sich nur um einen
Basiswechsel des Definitionsraums. Außerdem ist jeder Unterraum vom Rang
höchstens k das Bild einer linearen Abbildung auf dem k-dimensionalen Raum.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

section Split

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Ein linearer Schnitt s von f zerlegt V in den Kern von f und das Ziel W. -/
noncomputable def splitEquiv (f : V →ₗ[F] W) (s : W →ₗ[F] V) (hs : ∀ w, f (s w) = w) :
    V ≃ₗ[F] (LinearMap.ker f × W) where
  toFun v := (⟨v - s (f v), by
    rw [LinearMap.mem_ker, f.map_sub, hs, sub_self]⟩, f v)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change (x + y) - s (f (x + y)) = (x - s (f x)) + (y - s (f y))
      rw [f.map_add, s.map_add]
      abel
    · exact f.map_add x y
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • x - s (f (c • x)) = c • (x - s (f x))
      rw [f.map_smul, s.map_smul, smul_sub]
    · exact f.map_smul c x
  invFun p := p.1.val + s p.2
  left_inv x := by
    change (x - s (f x)) + s (f x) = x
    exact sub_add_cancel _ _
  right_inv p := by
    have hp : f (p.1.val + s p.2) = p.2 := by
      rw [f.map_add, hs, LinearMap.mem_ker.mp p.1.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (p.1.val + s p.2) - s (f (p.1.val + s p.2)) = p.1.val
      rw [hp, add_sub_cancel_right]
    · exact hp

/-- Unter der Zerlegung wird f zur Projektion auf die zweite Komponente. -/
theorem split_symm_apply (f : V →ₗ[F] W) (s : W →ₗ[F] V) (hs : ∀ w, f (s w) = w)
    (p : LinearMap.ker f × W) : f ((splitEquiv f s hs).symm p) = p.2 := by
  change f (p.1.val + s p.2) = p.2
  rw [f.map_add, hs, LinearMap.mem_ker.mp p.1.property, zero_add]

/-- Zwei surjektive lineare Abbildungen mit gleichem Ziel unterscheiden sich
nur um einen Automorphismus des endlichdimensionalen Definitionsraums. -/
theorem change_of_surjective [Module.Finite F V] (f g : V →ₗ[F] W)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    ∃ b : V ≃ₗ[F] V, ∀ x, f x = g (b x) := by
  -- Lineare Schnitte beider Abbildungen
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨t, ht⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  have hs' : ∀ w, f (s w) = w := fun w => LinearMap.congr_fun hs w
  have ht' : ∀ w, g (t w) = w := fun w => LinearMap.congr_fun ht w
  -- Die Kerne haben nach dem Rangsatz dieselbe Dimension
  have hr : LinearMap.range f = LinearMap.range g := by
    rw [LinearMap.range_eq_top.mpr hf, LinearMap.range_eq_top.mpr hg]
  have hk : Module.finrank F (LinearMap.ker f) = Module.finrank F (LinearMap.ker g) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    rw [hr] at h1
    omega
  obtain ⟨e⟩ : Nonempty (LinearMap.ker f ≃ₗ[F] LinearMap.ker g) :=
    ⟨LinearEquiv.ofFinrankEq _ _ hk⟩
  -- Zusammensetzen der beiden Zerlegungen
  refine ⟨(splitEquiv f s hs').trans
    ((LinearEquiv.prodCongr e (LinearEquiv.refl F W)).trans (splitEquiv g t ht').symm),
    fun x => ?_⟩
  exact (split_symm_apply g t ht' (e (splitEquiv f s hs' x).1, f x)).symm

end Split

/-- Abbildungen mit gleichem Bild gehen durch einen Basiswechsel des
Definitionsraums auseinander hervor. -/
theorem source_change {d k : ℕ} (f g : Columns d k)
    (h : LinearMap.range f = LinearMap.range g) :
    ∃ b : BasisChange k, ∀ x, f x = g (b x) := by
  have hf : ∀ x, f x ∈ LinearMap.range g := by
    intro x
    rw [← h]
    exact LinearMap.mem_range.mpr ⟨x, rfl⟩
  have hg : ∀ x, g x ∈ LinearMap.range g := fun x => LinearMap.mem_range.mpr ⟨x, rfl⟩
  -- Beide Abbildungen sind surjektiv auf das gemeinsame Bild
  have sf : Function.Surjective (f.codRestrict (LinearMap.range g) hf) := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ LinearMap.range f := by
      rw [h]
      exact hy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy'
    exact ⟨x, Subtype.ext hx⟩
  have sg : Function.Surjective (g.codRestrict (LinearMap.range g) hg) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨b, hb⟩ := change_of_surjective _ _ sf sg
  exact ⟨b, fun x => congrArg Subtype.val (hb x)⟩

/-- Abschneiden auf die ersten r Koordinaten. -/
def truncate {r k : ℕ} (h : r ≤ k) : Vec k →ₗ[F] Vec r where
  toFun x := fun i => x (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Das Abschneiden ist surjektiv: Man ergänzt die fehlenden Koordinaten durch null. -/
theorem truncate_surjective {r k : ℕ} (h : r ≤ k) :
    Function.Surjective (truncate h) := by
  intro y
  refine ⟨fun j => if hj : j.val < r then y ⟨j.val, hj⟩ else 0, ?_⟩
  funext i
  change (if hj : i.val < r then y ⟨i.val, hj⟩ else 0) = y i
  exact dif_pos i.isLt

/-- Jeder Unterraum vom Rang höchstens k ist das Bild einer linearen Abbildung
auf dem k-dimensionalen Raum. -/
theorem realize_range {d k : ℕ} (U : Plane d) (hu : rankOf U ≤ k) :
    ∃ f : Columns d k, LinearMap.range f = U := by
  -- Koordinaten bezüglich einer Basis von U
  obtain ⟨e⟩ : Nonempty (Vec (rankOf U) ≃ₗ[F] U) :=
    ⟨(Module.finBasis F U).equivFun.symm⟩
  refine ⟨U.subtype.comp (e.toLinearMap.comp (truncate hu)), ?_⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    rw [← hx]
    exact (e (truncate hu x)).property
  · intro y hy
    obtain ⟨x, hx⟩ := truncate_surjective hu (e.symm ⟨y, hy⟩)
    refine LinearMap.mem_range.mpr ⟨x, ?_⟩
    change (e (truncate hu x)).val = y
    exact congrArg Subtype.val ((congrArg e hx).trans (e.apply_symm_apply ⟨y, hy⟩))

end Gruppen2048.Binary.Space
