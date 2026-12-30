module

public import Gruppen2048.QuarticFlatStrong
public import Gruppen2048.QuarticFlatBottom

/-! Extract a strong scalar cocycle from every flat label, in arbitrary middle dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Bottom

open Third Third.Layers Third.Layers.Model FactorModel

open scoped commutatorElement

variable {d e : ℕ} (p : Fourth.Label d e 1 1) {r : Next p.1.1 1}

noncomputable def base (ht : r.T = 0) : Base d e := ⟨p.1.1.s,r.character,r.flat_character ht⟩

noncomputable def projection' (hr : Fourth.Reads p r) (ht : r.T = 0) :
    (base p ht).Projection (Fourth.Label.GroupOf p) where
  p := (down (law p) (p.1.1.over p.1.2)).comp (projection p.2.property.1)
  surj := (down_surjective (law p) (p.1.1.over p.1.2)).comp (projection_surjective _)
  z := axis p
  ker i _ := Prod.ext (p.1.1.kernel.proj_inc (fromField i)) rfl
  cover := by
    intro x h
    obtain ⟨z,hz⟩ := (down_eq_one (law p) (p.1.1.over p.1.2) x.q).mp h
    refine ⟨toField z,toField x.k.toAdd,FactorModel.Model.ext ?_ ?_⟩
    · apply Multiplicative.toAdd.injective
      exact toField_inj rfl
    · have he : fromField (toField z) = z := toField_inj rfl
      rw [axis,he]
      exact hz.symm
  inj := fun h => axis_inj p h
  add := axis_add p hr ht
  flip := shift p hr ht

theorem read_strong (hr : Fourth.Reads p r) (ht : r.T = 0) {j}
    (l : Base.Reads (projection' p hr ht) j) : (base p ht).Strong j := by
  let a := base p ht
  let b := projection' p hr ht
  obtain ⟨w,v,hv⟩ : ∃ w v, r.D w v ≠ 0 := by
    by_contra! h
    exact r.flat_nonzero ht (LinearMap.ext fun w => LinearMap.ext (h w))
  let x := firstFactor a.S w
  let y := firstFactor a.S v
  have hx : x ∈ series a.Q 1 := a.first w
  have hy : y ∈ series a.Q 1 := a.first v
  have he (u) : (l.f (firstFactor a.S u)).q =
      kernelElt (law p) (l.f (firstFactor a.S u)).q.val.2 :=
    val_injective (Prod.ext (congrArg (fun z : a.Q => z.2) (l.proj (firstFactor a.S u))) rfl)
  have hw (u) : p.1.1.kernel.proj (l.f (firstFactor a.S u)).q.val.2 = u :=
    congrArg (fun z : a.Q => z.1) (l.proj (firstFactor a.S u))
  have hc : Commute (l.f x).q (l.f y).q := by
    dsimp only [x,y]
    rw [he w,he v]; exact kernel_commute _ _ _
  have hD : r.D w v = (skew p.2.val (l.f x).q (l.f y).q).toAdd := by
    have hh := hr.2.2 (l.f x).q.val.2 (l.f y).q.val.2
    dsimp only [x,y] at hh
    rw [hw,hw,← he w,← he v] at hh
    exact hh
  have hc' : ⁅l.f x,l.f y⁆ = b.z 0 (toField (r.D w v)) := by
    rw [skew_eq _ _ _ hc]
    change _ = axis p 0 _
    rw [axis_zero]
    congr 1
    apply Multiplicative.toAdd.injective
    apply toField_inj
    rw [hD]; rfl
  refine ⟨x,hx,y,hy,?_⟩
  intro h
  obtain ⟨i,hi⟩ := l.mul x y (a.kills hx) (a.kills hy)
  obtain ⟨k,hk⟩ := l.mul y x (a.kills hy) (a.kills hx)
  have hxy : y*x = x*y := Subgroup.mem_center_iff.mp
    (((series_succ_eq_bot_iff 1).mp (twist_second a.S)).2 hx) y
  have h0 := exchange_iff.mpr hc'
  rw [hi,hk,hxy,b.add_right] at h0
  have hh := (b.inj (mul_right_cancel h0)).2
  rw [h] at hh
  exact hv (toField_inj (add_right_cancel
    ((zero_add _).trans hh) |>.symm.trans (map_zero toField).symm))

end Gruppen2048.Binary.Fourth.Flat.Bottom
