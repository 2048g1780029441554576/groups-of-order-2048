module
public import Gruppen2048.FlatWZSteps

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open LastPair ThirdSingle
namespace Steps
variable {G : Type} [Group G] [Finite G] {K : Type} {f : Param → K} {u v : Param}
    {b z h x : G} {a : K}

theorem ZMoves.kernel (m : ZMoves f) (p : Frame G 6) (c : AnyH f a b z)
    (hx : x*z⁻¹ ∈ series G 1) (ha : p.toAxes.a (x*z⁻¹) = 0)
    (hb : p.toAxes.b (x*z⁻¹) = 0) : AnyH f a b x := by
  by_cases hn : x*z⁻¹ ∈ series G 2
  · exact m.raise c hn
  obtain ⟨h,u,hu,he⟩ := c
  obtain ⟨hh,nh,ah,bh,hz⟩ := hu.radical p
  have hc : Nat.card (series G 1) = 128 := by rw [hu.shapeG.size];rfl
  have hm := radical_coset p hc hx hn ha hb hh nh ah bh
  apply m.raise (m.apply (show Seen f a b z h from ⟨u,hu,he⟩)).2.2.2.1
  rwa [← hz.eq,mul_inv_rev,← mul_assoc]

theorem ZMoves.axis (m : ZMoves f) (p : Frame G 6) (c : AnyH f a p.w z)
    (hx : x*z⁻¹ ∈ series G 1) (ha : p.toAxes.a (x*z⁻¹) = 0) :
    AnyH f a p.w x := by
  rcases casesF (p.toAxes.b (x*z⁻¹)) with hb|hb
  · exact m.kernel p c hx ha hb
  obtain ⟨_,ch⟩ := c
  apply m.kernel p (m.apply ch).1
  all_goals rw [mul_inv_rev,← mul_assoc]
  · exact mul_mem hx (inv_mem p.hw)
  · rw [p.toAxes.a_mul hx (inv_mem p.hw),ha,zero_add]
    have h := p.toAxes.a_mul (inv_mem p.hw) p.hw
    rw [inv_mul_cancel,p.toAxes.a_zero (one_mem _),p.aw,add_zero] at h
    exact h.symm
  rw [p.toAxes.b_mul hx (inv_mem p.hw),hb]
  have h := p.toAxes.b_mul p.hw (inv_mem p.hw)
  rw [mul_inv_cancel,p.toAxes.b_zero (one_mem _),p.bw] at h
  exact h.symm

theorem ZMoves.coset (m : ZMoves f) (c : AnyH f a b z) (hx : x*z⁻¹ ∈ series G 1) :
    AnyH f a b x := by
  obtain ⟨p,rfl,rfl⟩ := c.frame
  obtain ⟨w,k,hw,ha,hk,he⟩ := p.split_a hx
  have hh : AnyH f a p.w ((p.z^2)^k*p.z) := by
    rcases (show k = 0 ∨ k = 1 by omega) with hk'|hk'
    · simpa [hk'] using c
    obtain ⟨_,ch⟩ := c
    rw [hk',pow_one,← pow_succ]
    exact (m.apply ch).2.2.1
  have h : x*((p.z^2)^k*p.z)⁻¹ = w := by
    rw [mul_inv_rev,← mul_assoc,he,mul_inv_cancel_right]
  exact m.axis p hh (by rw [h];exact hw) (by rw [h];exact ha)

theorem ZMoves.fixH (m : ZMoves f) (c : AnyH f a b z) (e : At v b z h) : Seen f a b z h := by
  obtain ⟨_,u,hu,he⟩ := c
  have hc : Nat.card (series G 1) = 128 := by rw [hu.shapeG.size];rfl
  obtain ⟨p,d,rfl,rfl,rfl⟩ := hu.frame
  have hm : Seen f a p.w p.z d.h := ⟨u,hu,he⟩
  rcases same_h d hc e with rfl|rfl
  · exact hm
  exact (m.apply hm).2.2.2.2

#print axioms ZMoves.coset
#print axioms BMoves.hold
end Steps
end Gruppen2048.Flat.V
