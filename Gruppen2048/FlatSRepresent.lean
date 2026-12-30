module
public import Gruppen2048.FlatSObstruction

/-! Vollständigkeit der parametrisierten kurzen Modelle für e = 2. -/

@[expose] public section
namespace Gruppen2048.Flat.S

open Binary Chain PC
variable {i : I} {G : Type} [Group G] {d : ℕ}

structure Data (d : ℕ) where
  i : I
  t : Vec d → U
  ht : LabelsOk i t
  mark : ∃ x, B (t x) = true
  q : Factor.Coeff d

namespace Data
variable (a : Data d)
noncomputable def fac := (factor a.ht).family (centerBit a.i) a.q
abbrev M := a.fac.Model
end Data

namespace Coord
variable {p : Frame G 5} (c : Coord p i) (ch : Chart p.core d)

def place {t : Vec d → U} (hh : ∀ x, Runs c.map (ch.s x) (t x)) :
    Place (action i ∘ t) G where
  i := c.map
  s := ch.s
  zero := ch.zero
  bij := by
    let e : (K i × Vec d) ≃ ch.factor.Model :=
      { toFun := fun a => ⟨c.e a.1,a.2⟩
        invFun := fun a => (c.e.symm a.a,a.v)
        left_inv := fun a => by simp
        right_inv := fun a => by simp }
    exact ch.decode_bij.comp e.bijective
  cross := hh
  closed x y := by
    refine ⟨c.e.symm (ch.f x y),?_⟩
    change _ = (c.e (c.e.symm _)).val * _
    rw [MulEquiv.apply_symm_apply]
    exact (inv_mul_cancel_right _ _).symm

variable [Finite G]
include c in
theorem realize (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hs : ∀ x, p.toAxes.A (ch.s x) = 0) : ∃ a : Data d, Nonempty (a.M ≃* G) := by
  classical
  have hn (x : Vec d) : ∃ a : p.core, ∃ t,
      (x = 0 → a = 1 ∧ t = 0) ∧ (a.val ∈ series G 1) ∧ Runs c.map (a.val * ch.s x) t := by
    by_cases h : x = 0
    · subst x
      exact ⟨1,0,fun _ => ⟨rfl,rfl⟩,one_mem _,by
        intro k
        simp [ch.zero,neutral]⟩
    obtain ⟨a,ha,t,ht⟩ := c.align he (hs x)
    exact ⟨⟨a,p.core_le ha⟩,t,fun he => (h he).elim,ha,ht⟩
  choose a t ha using hn
  let ch' := ch.change a ((ha 0).1 rfl).1
  have hs' (x) : p.toAxes.A (ch'.s x) = 0 := by
    change p.toAxes.A ((a x).val * ch.s x) = 0
    rw [p.toAxes.A_mul,p.A_zero (ha x).2.1,hs,zero_add]
  have hr (x) : Runs c.map (ch'.s x) (t x) := (ha x).2.2
  obtain ⟨x,hx⟩ := p.marked_B ch' hs'
  have hm : ∃ x, B (t x) = true := ⟨x,c.mark (hr x) hx⟩
  let r := c.place ch' hr
  have ht := planes r.factor ((ha 0).1 rfl).2 hm
  obtain ⟨q,f,hf⟩ := (factor ht).complete (centerBit i) r.factor
  exact ⟨⟨i,t,ht,hm,q⟩,⟨f.trans r.iso⟩⟩

end Coord

theorem represent [Finite G] (s : Shape G (d+1) 2 1) : ∃ a : Data d, Nonempty (a.M ≃* G) := by
  obtain ⟨p,ch,h,_⟩ := s.two
  obtain ⟨i,⟨c⟩⟩ := coord p s.plane_size
  exact c.realize ch s.plane_size h

end Gruppen2048.Flat.S
