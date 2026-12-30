module
public import Gruppen2048.FlatWSigns

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
namespace Steps
variable {K : Type} {f : Param → K} {u v : Param}

structure Outer (f : Param → K) : Prop where
  moves : ∀ (u : Param) (l m n : Bool), allowed u.1.s l m n →
    AnyH f (f u) (baseB u) (baseZ u * tail u l m n)

theorem Outer.reach (g : Outer f) (s : ZMoves f)
    {z h : GroupOf u} (c : At v (baseB u) z h) : Seen f (f u) (baseB u) z h := by
  obtain ⟨p,d,hb,hz,_⟩ := point_scene u
  obtain ⟨ha,hc⟩ := c.flags p
  obtain ⟨k,l,m,n,hk⟩ := (triple u).all z
  have he : z = (triple u).inc k * tail u l m n := by
    simpa only [tail,tailWord,mul_assoc] using hk
  obtain ⟨ha',hc'⟩ := flags_tail u p hb hz l m n
  have h₁ : (triple u).inc k ∉ series (GroupOf u) 1 := by
    intro ht
    have hu : p.toAxes.A ((triple u).inc k) = 0 := bit_zero.mpr (br_first p.hu ht)
    rw [he,p.toAxes.A_mul,hu,ha',zero_add] at ha
    exact zero_ne_one ha
  have hm : (triple u).inc k * (baseZ u)⁻¹ ∈ series (GroupOf u) 1 := by
    have ho : Index.odd k = true := by
      cases h : Index.odd k
      · exact (h₁ ((good u).one.mpr h)).elim
      rfl
    rw [baseZ,← map_inv,← map_mul,(good u).one]
    change Index.odd _ = false
    have hzi : Index.odd (u.1.s.i.Z⁻¹) = true := by
      have hh := Index.odd_mulN u.1.s.i.Z u.1.s.i.Z⁻¹
      rw [mul_inv_cancel,Index.hz,show Index.odd (1 : u.1.s.i.N) = false from o1 _] at hh
      cases ht : Index.odd (u.1.s.i.Z⁻¹) <;> simp [ht] at hh ⊢
    rw [Index.odd_mulN,ho,hzi];rfl
  have h₂ : z * (baseZ u * tail u l m n)⁻¹ ∈ series (GroupOf u) 1 := by
    rw [he,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact hm
  have h₃ : p.toAxes.C (z*(baseZ u * tail u l m n)⁻¹) = 0 :=
    bit_zero.mpr (br_first p.ht h₂)
  have he' := p.toAxes.C_mul (z*(baseZ u * tail u l m n)⁻¹) (baseZ u * tail u l m n)
  rw [inv_mul_cancel_right,h₃,zero_add,hc,p.toAxes.C_mul,← hz,p.toAxes.C_z] at he'
  have hy : p.toAxes.C (tail u l m n) = 0 := add_left_cancel (by rw [add_zero,← he'])
  exact s.fixH (s.coset (g.moves u l m n (hc'.mp hy)) h₂) c

theorem Outer.hold (g : Outer f) (z : ZMoves f) (s : Same f)
    (u v : Param) (e : HoldB u v) : f u = f v := by
  obtain ⟨k,hb⟩ := e
  have hv : At v (baseB u) (k.symm (baseZ v)) (k.symm (baseH v)) :=
    ⟨k.symm,k.symm_apply_eq.mpr hb.symm,rfl,rfl⟩
  exact s.apply (g.reach z hv) hv

theorem generated (b : BMoves f) (z : ZMoves f) (g : Outer f) (s : Same f)
    (he : label u = label v) : f u = f v :=
  distinct_by (g.hold z s) (b.hold s) he

#print axioms generated
end Steps
end Gruppen2048.Flat.V
