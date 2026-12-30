module

public import Gruppen2048.FlatNormal

/-! Die kurzen Präsentationen für die Kerne der Ordnungen 64 und 128. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] {i n : ℕ} {x y : G}

theorem Line.extract [Finite G] (l : Line G i) (hx : x ∈ series G i)
    (nx : x ∉ series G (i+1)) (hy : y ∈ series G i) :
    ∃ (k : Fin 2) (u : G), u ∈ series G (i+1) ∧ y = x^k.val * u := by
  by_cases h : y ∈ series G (i+1)
  · exact ⟨0,y,h,by simp⟩
  refine ⟨1,x⁻¹*y,mul_mem_of_index l.index (inv_mem hx) hy ?_ h,by simp⟩
  simpa using nx

namespace Frame

variable (p : Frame G n)

theorem rot_w : p.z*p.w*p.z⁻¹ = p.r⁻¹*p.w := by
  rw [r,commutatorElement_def]
  group

variable [Finite G]

theorem c_five : p.c ∈ series G 5 := by
  have hh : bit 4 ⁅p.r,p.w⁆ = bit 2 p.r * p.toAxes.a p.w :=
    p.l₂.scale (fun y => bit 4 ⁅y,p.w⁆)
      (fun _ hy _ hz => p.l₄.left p.w (br_first hy p.hw) (br_first hz p.hw))
      (fun _ hy => bit_zero.mpr (br_first hy p.hw)) p.ht p.nt p.hr
  rw [p.aw,mul_zero] at hh
  exact bit_zero.mp ((bit_swap 4 p.w p.r).trans hh)

theorem rot_r : ∃ v ∈ series G 4, p.z*p.r*p.z⁻¹ = p.r⁻¹*p.w^2*v := by
  let d := p.r^2 * ⁅p.r,p.z⁆⁻¹
  have h := p.s _ p.hr
  have h' := br_mem p.hr p.z
  have hd : d ∈ series G 3 := mul_mem (series_antitone (by decide : 3 ≤ 4) h) (inv_mem h')
  have nd : d ∉ series G 4 := by
    intro he
    have hh := (Subgroup.mul_mem_cancel_left _ h).mp he
    exact p.toTower.shift le_rfl (by have := p.long; omega) p.hr p.nr (inv_mem_iff.mp hh)
  have he : (p.w^2)⁻¹*d ∈ series G 4 :=
    mul_mem_of_index p.l₃.index (inv_mem p.hs) hd (by simpa using p.ns) nd
  refine ⟨_,he,?_⟩
  have ha := p.abelian p.hr (series_antitone (by decide : 2 ≤ 3) h')
  rw [mul_assoc (p.r⁻¹),mul_inv_cancel_left,show d = p.r^2 * ⁅p.r,p.z⁆⁻¹ from rfl,← mul_assoc (p.r⁻¹),sq p.r,inv_mul_cancel_left,
    ha.inv_right.eq,commutatorElement_def]
  group

include p in
omit [Finite G] in
theorem top_power (hx : x ∈ series G (n-1)) (nx : x ≠ 1)
    (hy : y ∈ series G (n-1)) : ∃ k : Fin 2, y = x^k.val := by
  by_cases h : y = 1
  · exact ⟨0,by simp [h]⟩
  obtain ⟨_,_,hh⟩ := (Nat.card_eq_two_iff' (1 : series G (n-1))).mp p.top_card
  have he : y = x := congrArg Subtype.val
    ((hh ⟨y,hy⟩ (fun he => h (congrArg Subtype.val he))).trans
      (hh ⟨x,hx⟩ (fun he => nx (congrArg Subtype.val he))).symm)
  exact ⟨1,by simp [he]⟩

theorem three (a : Frame G 5) : ∃ γ l₀ : Fin 2,
    a.w^4 = 1 ∧ a.r^4 = 1 ∧ Commute a.w a.r ∧
    a.z*a.w*a.z⁻¹ = a.r⁻¹*a.w ∧
    a.z*a.r*a.z⁻¹ = a.r⁻¹*a.w^2*(a.r^2)^γ.val ∧ a.z^4 = (a.r^2)^l₀.val := by
  have hv := a.s _ a.hr
  have nv : a.r^2 ≠ 1 := fun h => a.nv (by rw [h]; exact one_mem _)
  obtain ⟨v,hv',he⟩ := a.rot_r
  obtain ⟨γ,hγ⟩ := a.top_power hv nv hv'
  obtain ⟨l,hl⟩ := a.top_power hv nv a.fourth
  refine ⟨γ,l,a.order_w,a.order_r,?_,a.rot_w,by rw [he,hγ],hl⟩
  have hh := a.c_five
  rw [a.stop,Subgroup.mem_bot] at hh
  exact commutatorElement_eq_one_iff_commute.mp hh

theorem four (a : Frame G 6) : ∃ κ γ η l₀ : Fin 2,
    a.w^8 = 1 ∧ a.r^4 = 1 ∧ ⁅a.w,a.r⁆ = (a.w^4)^κ.val ∧
    a.z*a.w*a.z⁻¹ = a.r⁻¹*a.w ∧
    a.z*a.r*a.z⁻¹ = a.r⁻¹*a.w^2*(a.r^2)^γ.val*(a.w^4)^η.val ∧ a.z^4 = (a.w^4)^l₀.val := by
  have hu : a.w^4 ∈ series G 5 := by
    simpa only [← pow_mul] using a.s.later (by decide : 2 ≤ 3) _ a.hs
  have nu : a.w^4 ≠ 1 := by
    intro h
    apply a.ns
    apply (a.s.square_iff a.l₂ (by decide : 2 ≤ 3) a.l₃ (a.line 5 (by decide) (by decide)) a.hs).mp
    rw [← pow_mul,show 2*2 = 4 from rfl,h]
    exact one_mem _
  obtain ⟨v,hv,he⟩ := a.rot_r
  obtain ⟨γ,t,ht,hγ⟩ := a.l₄.extract (a.s _ a.hr) a.nv hv
  obtain ⟨η,hη⟩ := a.top_power hu nu ht
  obtain ⟨κ,hκ⟩ := a.top_power hu nu a.deep
  obtain ⟨l,hl⟩ := a.top_power hu nu a.fourth
  refine ⟨κ,γ,η,l,a.order_w,a.order_r,hκ,a.rot_w,?_,hl⟩
  rw [he,hγ,hη,← mul_assoc]

end Frame
end Gruppen2048.Flat
