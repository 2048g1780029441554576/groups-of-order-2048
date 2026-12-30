module

public import Gruppen2048.QuarticFlatBottom

/-! Extract all relations of the chart from a flat label. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Bottom

open Third Third.Layers Third.Layers.Model FactorModel

open scoped commutatorElement

variable {d : ℕ} (p : Fourth.Label d 2 1 1) {r : Next p.1.1 1}

theorem match_axis (u : Fourth.Label.GroupOf p) (z : F)
    (hu : u.q = lastElt (law p) (fromField z)) : ∃ t, u = axis p z t := by
  refine ⟨toField u.k.toAdd,FactorModel.Model.ext ?_ hu⟩
  apply Multiplicative.toAdd.injective
  exact toField_inj rfl

theorem on_kernel {u : Fourth.Label.GroupOf p} (hu : u.q.val.1 = 0) :
    u.q = kernelElt (law p) u.q.val.2 :=
  val_injective (Prod.ext hu rfl)

theorem read (hr : Reads p r) (ht : r.T = 0) :
    Nonempty (Chart d (Fourth.Label.GroupOf p)) := by
  obtain ⟨P,⟨hs,hp,hq⟩,_⟩ := r.flat_plane ht
  have hf := p.2.property.1
  let L := p.1.1.kernel
  let u := law p
  let down' := (down u (p.1.1.over p.1.2)).comp (projection hf)
  have he (x y) : down' (x*y) = down' x * down' y := map_mul _ _ _
  have hd := det_D r.D r.laws.alt (r.flat_nonzero ht)
  refine ⟨⟨p.1.1.s,r.character,P,r.flat_character ht,hs,hq,
    fun x => x.q.val.1,fun x => L.proj x.q.val.2,?_,?_,?_,axis p,?_,?_,?_,
    fun h => axis_inj p h,axis_add p hr ht,shift p hr ht,?_,?_⟩⟩
  · intro v w
    obtain ⟨a,rfl⟩ := L.surj w
    exact ⟨FactorModel.lift hf (of u (v,a)),rfl,rfl⟩
  · exact fun x y => congrArg (fun z : Twist p.1.1.s => z.2) (he x y)
  · exact fun x y => congrArg (fun z : Twist p.1.1.s => z.1) (he x y)
  · exact fun _ _ => rfl
  · exact fun z _ => L.proj_inc (fromField z)
  · intro x hx hy
    obtain ⟨z,hz⟩ := (L.exact _).mp hy
    refine ⟨toField z,match_axis p x _ ?_⟩
    have h : fromField (toField z) = z := toField_inj rfl
    rw [h,on_kernel p hx,lastElt,← hz]
  · intro x y hy
    have hc : (⁅x,y⁆).q =
        lastElt u (fromField (det (P x.q.val.1) (L.proj y.q.val.2))) := by
      change projection hf ⁅x,y⁆ = _
      rw [map_commutatorElement]
      change ⁅x.q,y.q⁆ = _
      rw [on_kernel p hy,kernel_comm]
      change lastElt u (p.1.1.B x.q.val.1 (L.proj y.q.val.2)) = _
      rw [hp,hd]
      rfl
    obtain ⟨t,h⟩ := match_axis p _ _ hc
    exact ⟨t,exchange_iff.mpr h⟩
  · intro x y hx hy
    apply exchange_iff.mpr
    have h : Commute x.q y.q := by
      rw [on_kernel p hx,on_kernel p hy]
      exact kernel_commute _ _ _
    rw [skew_eq hf x y h,axis_zero]
    congr 1
    apply Multiplicative.toAdd.injective
    have h' := hr.2.2 x.q.val.2 y.q.val.2
    rw [hd,← on_kernel p hx,← on_kernel p hy] at h'
    exact h'.symm

end Gruppen2048.Binary.Fourth.Flat.Bottom
