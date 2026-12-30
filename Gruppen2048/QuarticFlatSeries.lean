module

public import Gruppen2048.QuarticFlatComm

/-! The nonzero restriction to the character kernel generates the
penultimate layer by commutation. The outer generator then supplies the
last layer. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble
open scoped commutatorElement

variable {n : ℕ} (a : Point n) (b : Vec 2)

theorem polar_exists : ∃ v w, a.polar (a.p v) w = 1 := by
  obtain ⟨v,hv⟩ : ∃ v, a.p v ≠ 0 := by
    by_contra! h
    exact a.nz (LinearMap.ext h)
  rcases scalar_cases (a.p v 0) with h | h
  · have h1 : a.p v 1 = 1 := (scalar_cases _).resolve_left (by
      intro hz
      apply hv
      funext i
      fin_cases i
      · exact h
      · exact hz)
    exact ⟨v,![1,0],by simp [polar_eq,h,h1]⟩
  · exact ⟨v,![0,1],by simp [polar_eq,h]⟩

theorem second_axis (hs : a.Spans b) (z : F) : a.elt b 0 z 0 ∈ series (a.GroupOf b) 2 := by
  rcases scalar_cases z with rfl | rfl
  · rw [elt_zero]; exact Subgroup.one_mem _
  obtain ⟨v,w,hw⟩ := a.polar_exists
  obtain ⟨u,t,he⟩ := a.first_lift b hs w
  let g : a.GroupOf b := ⟨⟨v,0,0,0⟩,false⟩
  have hh : ⁅g,a.elt b w u t⁆ ∈ series (a.GroupOf b) 2 := by
    rw [series_succ 1,Subgroup.commutator_comm]
    exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) he)
  rw [comm_elt] at hh
  simpa [g,hw,show a.polar 0 w = 0 by simp [polar,plane]] using hh

theorem third_axis (hs : a.Spans b) (t : F) : a.elt b 0 0 t ∈ series (a.GroupOf b) 3 := by
  have hh : ⁅a.outer b,a.elt b 0 t 0⁆ ∈ series (a.GroupOf b) 3 := by
    rw [series_succ 2,Subgroup.commutator_comm]
    exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (a.second_axis b hs t))
  rw [comm_tail] at hh
  exact hh

theorem second_all (hs : a.Spans b) (z t : F) :
    a.elt b 0 z t ∈ series (a.GroupOf b) 2 := by
  have hh := (series (a.GroupOf b) 2).mul_mem (a.second_axis b hs z)
    (series_antitone (by decide +kernel : 2 ≤ 3) (a.third_axis b hs t))
  simpa [elt_mul,plane] using hh

theorem first_all (hs : a.Spans b) (w : Vec 2) (z t : F) :
    a.elt b w z t ∈ series (a.GroupOf b) 1 := by
  obtain ⟨x,y,h⟩ := a.first_lift b hs w
  have hh := (series (a.GroupOf b) 1).mul_mem h
    (series_antitone (by decide +kernel : 1 ≤ 2) (a.second_all b hs (z-x) (t-y)))
  simpa [elt_mul,plane,add_sub_cancel] using hh

theorem first_eq (hs : a.Spans b) : series (a.GroupOf b) 1 = a.layer b 1 := by
  apply le_antisymm (a.upper_one b)
  rintro _ ⟨w,z,t,rfl,_,_⟩
  exact a.first_all b hs w z t

theorem second_eq (hs : a.Spans b) : series (a.GroupOf b) 2 = a.layer b 2 := by
  apply le_antisymm (a.upper_two b)
  rintro _ ⟨w,z,t,rfl,hw,_⟩
  rw [hw le_rfl]
  exact a.second_all b hs z t

theorem third_eq (hs : a.Spans b) : series (a.GroupOf b) 3 = a.layer b 3 := by
  apply le_antisymm (a.upper_three b)
  rintro _ ⟨w,z,t,rfl,hw,hz⟩
  rw [hw (by decide +kernel),hz le_rfl]
  exact a.third_axis b hs t

end Gruppen2048.Binary.Fourth.Flat.Point
