module

public import Gruppen2048.QuarticFlatLayer

/-! Commutators with middle elements. The first coordinate is the
symplectic pairing against the restriction of the plane map. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble
open scoped commutatorElement

variable {n : ℕ} (a : Point n) (b : Vec 2)

theorem exchange (u : a.Kernel) (w : Vec 2) (z t c d : F) :
    u * ⟨0,w,z+c,t+d⟩ =
      (⟨0,0,a.polar (a.p u.x) w + c,a.polar u.w w + d⟩ : a.Kernel) * (⟨0,w,z,t⟩ * u) := by
  change Kernel.product u _ = Kernel.product _ (Kernel.product _ _)
  have h0 (x) : a.plane x 0 = 0 := by simp [plane]
  have h1 (x) : a.plane 0 x = 0 := by simp [plane]
  have h2 (x) : a.level x 0 = 0 := by simp [level,bil]
  have h3 (x) : a.level 0 x = 0 := by simp [level,bil]
  apply Kernel.ext <;> simp only [Kernel.product,polar,map_zero,h0,h1,h2,h3,zero_add,add_zero]
  · exact add_comm _ _
  · abel
  · ring_nf
    simp [show (2 : F) = 0 from by decide +kernel]

theorem comm_elt (g : a.GroupOf b) (w : Vec 2) (z t : F) :
    ⁅g,a.elt b w z t⁆ = a.elt b 0
      (a.polar (a.p g.fst.x) w + if g.snd then a.polar b w else 0)
      (a.polar g.fst.w w + if g.snd then z else 0) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,mul_assoc]
  obtain ⟨u,_|_⟩ := g
  · simp only [elt,mk_ff,Bool.false_eq_true,ite_false]
    congr 1
    simpa only [add_zero] using a.exchange u w z t 0 0
  · simp only [elt,mk_tf,mk_ft,ite_true]
    congr 1
    have hh : a.auto b ⟨0,w,z,t⟩ = ⟨0,w,z+a.polar b w,t+z⟩ := by
      change a.turn b _ = _
      simp [turn,show ∀ x, a.plane x 0 = 0 by simp [plane]]
    rw [hh]
    exact a.exchange u w z t _ _

theorem upper_two : series (a.GroupOf b) 2 ≤ a.layer b 2 := by
  rw [series_succ 1,sup_le_iff,Subgroup.closure_le,Subgroup.commutator_comm,
    Subgroup.commutator_le]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,z,t,rfl,_,_⟩ := a.upper_one b hx
    exact ⟨_,_,_,a.square_elt b w z t,fun _ => rfl,by omega⟩
  · intro g _ x hx
    obtain ⟨w,z,t,rfl,_,_⟩ := a.upper_one b hx
    exact ⟨_,_,_,a.comm_elt b g w z t,fun _ => rfl,by omega⟩

theorem comm_tail (g : a.GroupOf b) (z t : F) :
    ⁅g,a.elt b 0 z t⁆ = a.elt b 0 0 (if g.snd then z else 0) := by
  simp [comm_elt,polar,plane]

theorem upper_three : series (a.GroupOf b) 3 ≤ a.layer b 3 := by
  rw [series_succ 2,sup_le_iff,Subgroup.closure_le,Subgroup.commutator_comm,
    Subgroup.commutator_le]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,z,t,rfl,_,_⟩ := a.upper_two b hx
    exact ⟨_,_,_,a.square_elt b w z t,fun _ => rfl,fun _ => rfl⟩
  · intro g _ x hx
    obtain ⟨w,z,t,rfl,hw,_⟩ := a.upper_two b hx
    rw [hw le_rfl]
    exact ⟨_,_,_,a.comm_tail b g z t,fun _ => rfl,fun _ => rfl⟩

theorem elementary : Flat.Elementary (a.GroupOf b) := by
  intro g hg
  obtain ⟨w,z,t,rfl,hw,_⟩ := a.upper_two b hg
  rw [hw le_rfl,square_elt,show a.plane 0 0 = 0 by simp [plane],elt_zero]

theorem fourth : series (a.GroupOf b) 4 = ⊥ := by
  apply (series_succ_eq_bot_iff 3).mpr
  refine ⟨fun g hg => a.elementary b g (series_antitone (by decide +kernel : 2 ≤ 3) hg),?_⟩
  intro g hg
  obtain ⟨w,z,t,rfl,hw,hz⟩ := a.upper_three b hg
  rw [hw (by decide +kernel),hz le_rfl]
  exact Subgroup.mem_center_iff.mpr fun x =>
    commutatorElement_eq_one_iff_commute.mp (by simp [comm_tail,elt_zero])

end Gruppen2048.Binary.Fourth.Flat.Point
