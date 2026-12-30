module

public import Gruppen2048.QuarticFlatSkew
public import Gruppen2048.QuarticFlatAxes
public import Gruppen2048.CubicCrossChange

/-! Every isomorphism of parents induces a unique map on the top space, and each basis change lifts to a suitable parent. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a b : Base d e}

def Above (P : a.Q ≃* b.Q) (g : BasisChange d) := ∀ x : a.Q, (P x).2 = g x.2

theorem at_top (P : a.Q ≃* b.Q) : ∃ g, Above P g := by
  have he (x : a.Q) : (P x).2 = 0 ↔ x.2 = 0 := by
    rw [← Frame.twist_mem_first,← Frame.twist_mem_first,← series_iso P 1]
    constructor
    · intro h
      obtain ⟨y,hy,hh⟩ := Subgroup.mem_map.mp h
      exact (P.injective hh) ▸ hy
    · exact fun h => Subgroup.mem_map_of_mem P.toMonoidHom h
  let f := fun v : Vec d => (P (0,v)).2
  have hf (x : a.Q) : (P x).2 = f x.2 := by
    let v : a.Q := (0,x.2)
    have hh : firstFactor a.S x.1 * v = x := by
      change (x.1+0+cross a.S 0 x.2,0+x.2) = x
      simp [cross]; rfl
    have h := congrArg (fun u : a.Q => (P u).2) hh
    rw [map_mul] at h
    change (P (firstFactor a.S x.1)).2 + f x.2 = _ at h
    rw [(he _).mpr rfl,zero_add] at h
    exact h.symm
  have hm (x y) : f (x+y) = f x + f y := by
    let u : a.Q := (0,x)
    let v : a.Q := (0,y)
    have hh := hf (u*v)
    rw [map_mul] at hh
    exact hh.symm
  obtain ⟨g,hg⟩ := Point.linear_change f hm fun v => (he (0,v)).mp
  exact ⟨g,fun x => (hf x).trans (hg x.2).symm⟩

theorem change (a : Base d e) (g : BasisChange d) :
    ∃ (b : Base d e) (P : a.Q ≃* b.Q), Above P g ∧ ∀ x, b.c (P x) = a.c x := by
  let q := fun x => quad a.S (g.symm x)
  have he : Set.range q = Set.range (quad a.S) :=
    Set.ext fun y => ⟨fun ⟨x,h⟩ => ⟨g.symm x,h⟩,fun ⟨x,h⟩ => ⟨g x,by simp [q,h]⟩⟩
  obtain ⟨s,hs⟩ := quad_complete q (by simp [q,quad_zero])
    (fun x y z => by simp only [q,map_add]; exact quad_polar _ _ _ _)
    (by rw [he,quad_span])
  let b : Base d e := ⟨s,a.C.comp g.symm.toLinearMap,fun h => a.nz (LinearMap.ext fun x => by
    have hh := LinearMap.congr_fun h (g x)
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,g.symm_apply_apply,
      LinearMap.zero_apply] using hh)⟩
  have hq (x) : (1 : BasisChange e) (quad a.S x) = quad b.S (g x) := by
    change quad a.S x = quad s (g x)
    rw [hs]; simp only [q,g.symm_apply_apply]
  obtain ⟨u,_,hu⟩ := cross_change a.S b.S g 1 hq
  let P : a.Q ≃* b.Q := {
    toFun x := (x.1 + u x.2,g x.2)
    invFun y := (y.1 - u (g.symm y.2),g.symm y.2)
    left_inv x := by simp; rfl
    right_inv x := by simp; rfl
    map_mul' x y := by
      apply Prod.ext
      · change x.1+y.1+cross a.S x.2 y.2+u (x.2+y.2) =
          x.1+u x.2+(y.1+u y.2)+cross b.S (g x.2) (g y.2)
        rw [add_assoc,show cross a.S x.2 y.2 + u (x.2+y.2) = _ from hu x.2 y.2]
        abel
      · exact map_add g _ _ }
  exact ⟨b,P,fun _ => rfl,fun x => congrArg a.C (g.symm_apply_apply x.2)⟩

end Gruppen2048.Binary.Fourth.Flat.Base
