module
public import Gruppen2048.FlatVMove
public import Gruppen2048.FlatVSpine

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {G : Type} [Group G] {b z h : G} {u : Param}

theorem home (u : Param) : At u (baseB u) (baseZ u) (baseH u) :=
  ⟨MulEquiv.refl _,rfl,rfl,rfl⟩

theorem At.shapeG (c : At u b z h) : Shape G 4 3 2 := by
  obtain ⟨e,_⟩ := c
  exact (u.1.shape u.2).iso e

theorem At.bprime (c : At u b z h) : Prime b := by
  obtain ⟨e,rfl,_⟩ := c
  exact (prime u).map e

variable [Finite G]

theorem At.frame (c : At u b z h) :
    ∃ (p : Frame G 6) (d : Rad p), p.w = b ∧ p.z = z ∧ d.h = h := by
  obtain ⟨T⟩ := c.shapeG.tower
  obtain ⟨e,rfl,rfl,rfl⟩ := c
  obtain ⟨p,d,hb,hz,hh⟩ := point_scene u
  rw [← hb,← hz,← hh]
  let a : Axes G := {
    toStart := T.toStart
    t := e p.t
    u := e p.u
    z := e p.z
    ht := (mem_e _ _ _).mpr p.ht
    nt := mt (mem_e _ _ _).mp p.nt
    hu := (mem_e _ _ _).mpr p.hu
    nu := mt (mem_e _ _ _).mp p.nu
    cz := by rw [← map_commutatorElement,mem_e];exact p.cz
    az := by rw [← map_commutatorElement,mem_e];exact p.az }
  let t : Tower G 6 := ⟨a,T.long,T.stop,T.line⟩
  have ha : a.a (e p.w) = 0 := by
    change bit 4 ⁅e p.t,e p.w⁆ = 0
    rw [bit_zero,← map_commutatorElement,mem_e]
    exact bit_zero.mp p.aw
  have hb' : a.b (e p.w) = 1 := by
    change bit 2 ⁅e p.w,e p.z⁆ = 1
    rw [bit_one,← map_commutatorElement,mem_e]
    exact bit_one.mp p.bw
  let f : Frame G 6 := ⟨t,e p.w,(mem_e _ _ _).mpr p.hw,ha,hb'⟩
  have hd : f.toAxes.a (e d.h) = 0 := by
    change bit 4 ⁅e p.t,e d.h⁆ = 0
    rw [bit_zero,← map_commutatorElement,mem_e]
    exact bit_zero.mp d.a
  exact ⟨f,⟨e d.h,(mem_e _ _ _).mpr d.mem,mt (mem_e _ _ _).mp d.non,hd,d.hz.map e⟩,rfl,rfl,rfl⟩

theorem At.flags (c : At u b z h) (p : Frame G 6) :
    p.toAxes.A z = 1 ∧ p.toAxes.C z = 1 := by
  obtain ⟨q,d,_,rfl,_⟩ := c.frame
  constructor
  · have hh := p.l₃.br p.l₄ q.hu q.nu p.hu q.z
    rw [bit_one.mpr p.nu,one_mul,bit_one.mpr q.az] at hh
    exact hh
  have hh := p.l₂.br p.l₃ q.ht q.nt p.ht q.z
  rw [bit_one.mpr p.nt,one_mul,bit_one.mpr q.cz] at hh
  exact hh

theorem At.radical (c : At u b z h) (p : Frame G 6) :
    h ∈ series G 1 ∧ h ∉ series G 2 ∧ p.toAxes.a h = 0 ∧ p.toAxes.b h = 0 ∧ Commute h z := by
  obtain ⟨q,d,_,rfl,rfl⟩ := c.frame
  have hb : p.toAxes.b d.h = 0 := bit_zero.mpr (d.deep p.z)
  have he := p.toAxes.pair d.mem p.hw
  rw [bit_zero.mpr (d.pair₄ p.hw),p.bw,mul_one,hb,zero_mul,add_zero] at he
  exact ⟨d.mem,d.non,he.symm,hb,d.hz⟩

theorem Prime.axes {x : G} (h : Prime x) (p : Frame G 6) :
    p.toAxes.a x = 0 ∧ p.toAxes.b x = 1 := by
  have hh := p.toAxes.square h.1
  rw [bit_one.mpr h.2] at hh
  rcases casesF (p.toAxes.a x) with ha|ha
  · rw [ha,mul_zero,zero_add] at hh
    exact ⟨ha,hh.symm⟩
  rw [ha,mul_one,twice] at hh
  exact (one_ne_zero hh).elim

#print axioms At.frame
#print axioms At.radical
end Gruppen2048.Flat.V
