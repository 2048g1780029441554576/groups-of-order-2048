module

public import Gruppen2048.QuarticFlatJointRows

/-! Choosing a basis for the lower rows and splitting the coordinates of the middle space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}

open Module

abbrev Floor (d r : ℕ) := {X : Submodule F (Coeffs d) // finrank F X = r}

noncomputable def chart (X : Floor d r) : Vec r ≃ₗ[F] X.val :=
  (finBasisOfFinrankEq F X.val X.property).equivFun.symm

noncomputable def axisRows (X : Floor d r) : Rows d r :=
  X.val.subtype.comp (chart X).toLinearMap

theorem axis_range (X : Floor d r) : LinearMap.range (axisRows X) = X.val := by
  ext q
  exact ⟨fun ⟨x,hx⟩ => hx ▸ (chart X x).property,fun h => ⟨(chart X).symm ⟨q,h⟩,
    congrArg Subtype.val ((chart X).apply_symm_apply ⟨q,h⟩)⟩⟩

theorem axis_inj (X : Floor d r) : Function.Injective (axisRows X) :=
  X.val.subtype_injective.comp (chart X).injective

def Free (X : Floor d r) (Q : Rows d k) := ∀ z, Q z ∈ X.val → z = 0

theorem free_inj {X : Floor d r} {Q : Rows d k} (h : Free X Q) :
    Function.Injective ((axisRows X).coprod Q) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  rintro ⟨x,y⟩ hxy
  change axisRows X x + Q y = 0 at hxy
  have hy : y = 0 := h y (by
    rw [← (sub_eq_zero.mp (by rw [Pairing.deltaWords_sub_eq_add]; exact hxy) : axisRows X x = Q y),← axis_range X]
    exact LinearMap.mem_range_self _ _)
  rw [hy,map_zero,add_zero] at hxy
  exact Prod.ext (axis_inj X (hxy.trans (map_zero _).symm)) hy

theorem frame_exists (he : e = r + k) (C : Covec d) (hc : C ≠ 0)
    (X : Floor d r) (Q : Rows d k) (h : Free X Q) :
    ∃ (a : Base d e) (U : Vec e ≃ₗ[F] (Vec r × Vec k)), a.C = C ∧
      ∀ v, U (quad a.S v) = (read (axisRows X) v,read Q v) := by
  let L := (axisRows X).coprod Q
  have hd : finrank F (LinearMap.range L) = e := by
    rw [LinearMap.finrank_range_of_inj (free_inj h),finrank_prod,finrank_pi,finrank_pi,
      Fintype.card_fin,Fintype.card_fin,he]
  obtain ⟨s,hs⟩ := middle_all _ hd
  let a : Base d e := ⟨s,C,hc⟩
  have ha : middleSpace a.S = LinearMap.range L := hs
  obtain ⟨U,hu⟩ := row_lift a (axisRows X) (by
    rw [ha]
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,0),by simp [L]⟩)
  obtain ⟨V,hv⟩ := row_lift a Q (by
    rw [ha]
    rintro _ ⟨y,rfl⟩
    exact ⟨(0,y),by simp [L]⟩)
  let W := U.prod V
  have hw (v) : W (quad a.S v) = (read (axisRows X) v,read Q v) := Prod.ext (hu v) (hv v)
  have heq : finrank F (Vec e) = finrank F (Vec r × Vec k) := by
    simp [finrank_prod,he]
  have hi : Function.Injective W := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr
    apply LinearMap.dualMap_injective_iff.mp
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro l hl
    obtain ⟨x,hx⟩ := (dualVec r).surjective (l.comp (LinearMap.inl F _ _))
    obtain ⟨y,hy⟩ := (dualVec k).surjective (l.comp (LinearMap.inr F _ _))
    have hxy : L (x,y) = 0 := by
      apply Scalar.ext
      intro v
      change Scalar.value (axisRows X x + Q y) v = _
      rw [Scalar.add,read_value,read_value,hx,hy,LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
      have ht : l (W (quad a.S v)) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hl) _
      rw [hw] at ht
      simpa [Scalar.value,Third.diag_zero] using ht
    have hh := free_inj h (hxy.trans (map_zero L).symm)
    change (x,y) = (0,0) at hh
    rw [Prod.mk.injEq] at hh
    rw [hh.1,map_zero] at hx
    rw [hh.2,map_zero] at hy
    exact LinearMap.prod_ext hx.symm hy.symm
  exact ⟨a,LinearEquiv.ofBijective W ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi⟩,rfl,hw⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
