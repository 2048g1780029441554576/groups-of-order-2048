module

public import Gruppen2048.QuarticFlatModel

/-! The three nontrivial layers below the character quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble
open scoped commutatorElement

variable {n : ℕ} (a : Point n) (b : Vec 2)

def layer (i : ℕ) : Subgroup (a.GroupOf b) where
  carrier := {g | ∃ w z t, g = a.elt b w z t ∧ (2 ≤ i → w = 0) ∧ (3 ≤ i → z = 0)}
  one_mem' := ⟨0,0,0,rfl,fun _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨w,z,t,rfl,hw,hz⟩ ⟨v,u,s,rfl,hv,hu⟩
    exact ⟨_,_,_,a.elt_mul b w v z t u s,fun h => by rw [hw h,hv h,add_zero],
      fun h => by rw [hz h,hu h,add_zero]⟩
  inv_mem' := by
    rintro _ ⟨w,z,t,rfl,hw,hz⟩
    refine ⟨w,z,t + a.plane w w,inv_eq_of_mul_eq_one_right ?_,hw,hz⟩
    rw [elt_mul,twice,tensor_add_self,← add_assoc,tensor_add_self,zero_add,tensor_add_self,elt_zero]

theorem square_inner (u : a.Kernel) :
    (⟨u,false⟩ : a.GroupOf b)^2 =
      a.elt b 0 (a.polar (a.p u.x) u.w + a.plane (a.p u.x) (a.p u.x))
        (a.plane u.w u.w + a.level u.x u.x) := by
  rw [sq,mk_ff,elt]
  congr 1
  change Kernel.product u u = _
  simp only [Kernel.product,twice,tensor_add_self,zero_add]

theorem square_outer (u : a.Kernel) :
    ∃ z t, (⟨u,true⟩ : a.GroupOf b)^2 = a.elt b (a.p u.x + b) z t := by
  rw [sq,mk_tt]
  let v := u * a.auto b u * a.root b
  refine ⟨v.z,v.t,?_⟩
  change (⟨v,false⟩ : a.GroupOf b) = _
  rw [elt]
  congr 1
  apply Kernel.ext
  · exact add_zero _ |>.trans (twice _)
  · change u.w + (u.w + a.p u.x) + b = _
    rw [← add_assoc,twice,zero_add]
  · rfl
  · rfl

theorem upper_one : series (a.GroupOf b) 1 ≤ a.layer b 1 := by
  rw [series_one_eq]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨u,_|_⟩,rfl⟩
  · exact ⟨_,_,_,a.square_inner b u,by omega,by omega⟩
  · obtain ⟨z,t,h⟩ := a.square_outer b u
    exact ⟨_,_,_,h,by omega,by omega⟩

theorem first_lift (hs : a.Spans b) (w : Vec 2) :
    ∃ z t, a.elt b w z t ∈ series (a.GroupOf b) 1 := by
  obtain ⟨v,hv⟩ := hs w
  let u : a.Kernel := ⟨v,0,0,0⟩
  obtain ⟨z,t,he⟩ := a.square_outer b u
  have hh : a.elt b (a.p v + b) z t ∈ series (a.GroupOf b) 1 := he ▸ sq_mem _
  rcases hv with rfl | rfl
  · have hb : a.elt b b 0 0 ∈ series (a.GroupOf b) 1 := by
      change a.inc b (a.root b) ∈ _
      rw [inc,← gen_sq]
      exact sq_mem _
    have ht := (series (a.GroupOf b) 1).mul_mem hh hb
    rw [a.elt_mul,add_assoc,twice,add_zero] at ht
    exact ⟨_,_,ht⟩
  · exact ⟨z,t,hh⟩

end Gruppen2048.Binary.Fourth.Flat.Point
