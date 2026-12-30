module
public import Gruppen2048.FlatLWord

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open LastPair
variable {G : Type} [Group G] [Finite G] {p : Frame G 6} {x : G}

structure Rad (p : Frame G 6) where
  h : G
  mem : h ∈ series G 1
  non : h ∉ series G 2
  a : p.toAxes.a h = 0
  hz : Commute h p.z

theorem raw_rad (p : Frame G 6) (he : Nat.card (series G 1) = 128) :
    ∃ x ∈ series G 1, x ∉ series G 2 ∧ p.toAxes.a x = 0 ∧ p.toAxes.b x = 0 := by
  have hc := Subgroup.card_ker_mul_card_range p.toAxes.plane
  rw [MonoidHom.range_eq_top.mpr p.toAxes.plane_onto,Subgroup.card_top,Nat.card_congr
      (Multiplicative.toAdd : Multiplicative (F × F) ≃ _),Nat.card_prod,
      show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card],he] at hc
  have hn : ¬ p.toAxes.plane.ker ≤ (series G 2).subgroupOf (series G 1) := by
    intro h
    have hh := Subgroup.card_le_of_le h
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (series_antitone (by decide : 1 ≤ 2) (G := G))).toEquiv,p.toTower.size le_rfl (by decide)] at hh
    omega
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp hn
  change Multiplicative.ofAdd (p.toAxes.a y.val,p.toAxes.b y.val) = 1 at hy
  have hy' : (p.toAxes.a y.val,p.toAxes.b y.val) = (0,0) := congrArg Multiplicative.toAdd hy
  exact ⟨y.val,y.property,ny,congrArg Prod.fst hy',congrArg Prod.snd hy'⟩

theorem raise_rad (p : Frame G 6) {j : ℕ} (hj : 2 ≤ j) (hn : j+1 < 6)
    (hx : ⁅x,p.z⁆ ∈ series G (j+1)) :
    ∃ y ∈ series G 2, ⁅y*x,p.z⁆ ∈ series G (j+2) := by
  by_cases h : ⁅x,p.z⁆ ∈ series G (j+2)
  · exact ⟨1,one_mem _,by simpa⟩
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp (p.line j hj (by omega)).strict
  refine ⟨y,series_antitone hj hy,bit_zero.mp ?_⟩
  rw [(p.line (j+1) (by omega) hn).left _ (br_mem hy _) hx,
    bit_one.mpr (p.toTower.shift hj hn hy ny),bit_one.mpr h,twice]

theorem radical (p : Frame G 6) (he : Nat.card (series G 1) = 128) : Nonempty (Rad p) := by
  obtain ⟨x,hx,nx,ha,hb⟩ := raw_rad p he
  obtain ⟨y,hy,h₁⟩ := raise_rad p (j := 2) (by decide) (by decide)
    (x := x) (bit_zero.mp hb)
  obtain ⟨u,hu,h₂⟩ := raise_rad p (j := 3) (by decide) (by decide) h₁
  obtain ⟨v,hv,h₃⟩ := raise_rad p (j := 4) (by decide) (by decide) h₂
  rw [p.stop,Subgroup.mem_bot] at h₃
  have hm := mul_mem hv (mul_mem hu hy)
  have hl := series_antitone (by decide : 1 ≤ 2) hm
  refine ⟨⟨v*(u*y)*x,mul_mem hl hx,fun h => nx ((Subgroup.mul_mem_cancel_left _ hm).mp h),
    ?_,?_⟩⟩
  · rw [p.toAxes.a_mul hl hx,p.toAxes.a_zero hm,ha,add_zero]
  rw [mul_assoc,mul_assoc]
  exact commutatorElement_eq_one_iff_commute.mp h₃

namespace Rad
variable (d : Rad p)

theorem b : p.toAxes.b d.h = 0 := by rw [Axes.b,d.hz.commutator_eq,bit_identity]

theorem deep (x : G) : ⁅d.h,x⁆ ∈ series G 3 := by
  apply (bit_zero (i := 2)).mp
  rw [p.toAxes.action_zero d.mem d.a,d.b,zero_mul]

theorem sq₄ : d.h^2 ∈ series G 4 := by
  apply (bit_zero (i := 3)).mp
  rw [p.toAxes.square d.mem,d.b,zero_mul,add_zero]

theorem sq₅ : d.h^2 ∈ series G 5 := by
  apply p.toTower.terminal (by decide : 2 ≤ 4) d.sq₄
  intro j _ _
  rw [(d.hz.pow_left _).commutator_eq]
  exact one_mem _

theorem pair₄ {x : G} (hx : x ∈ series G 1) : ⁅d.h,x⁆ ∈ series G 4 := by
  apply (bit_zero (i := 3)).mp
  rw [p.toAxes.pair d.mem hx,d.a,d.b,zero_mul,zero_mul,add_zero]

end Rad

end Gruppen2048.Flat.V
