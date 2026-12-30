module
public import Gruppen2048.FlatWLayer

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open LastPair ThirdSingle
namespace Steps
variable {G : Type} [Group G] {K : Type} {f : Param → K} {u v : Param} {b z h : G} {a : K}

def Seen (f : Param → K) (a : K) (b z h : G) :=
  ∃ u, At u b z h ∧ f u = a

def Same (f : Param → K) :=
  ∀ u v, ∀ e : GroupOf u ≃* GroupOf v,
    e (baseB u) = baseB v → e (baseZ u) = baseZ v → e (baseH u) = baseH v → f u = f v

theorem Same.apply (s : Same f) (c : Seen f a b z h) (d : At v b z h) : a = f v := by
  obtain ⟨u,⟨e,rfl,rfl,rfl⟩,rfl⟩ := c
  obtain ⟨g,hb,hz,hh⟩ := d
  exact s u v (e.trans g.symm) (g.symm_apply_eq.mpr hb.symm)
    (g.symm_apply_eq.mpr hz.symm) (g.symm_apply_eq.mpr hh.symm)

theorem Seen.map {D : Type} [Group D] (c : Seen f a b z h) (e : G ≃* D) :
    Seen f a (e b) (e z) (e h) := by
  obtain ⟨u,hu,he⟩ := c
  exact ⟨u,hu.transport e,he⟩

structure BMoves (f : Param → K) : Prop where
  moves : ∀ u, let b := baseB u; let z := baseZ u; let h := baseH u
    Seen f (f u) (b*h) z h ∧ Seen f (f u) (b*⁅b,z⁆) z h ∧
    Seen f (f u) (b*b^2) z h ∧ Seen f (f u) (b*⁅b,z⁆^2) z h ∧
    Seen f (f u) (b*b^4) z h

theorem BMoves.apply (m : BMoves f) (c : Seen f a b z h) :
    Seen f a (b*h) z h ∧ Seen f a (b*⁅b,z⁆) z h ∧
    Seen f a (b*b^2) z h ∧ Seen f a (b*⁅b,z⁆^2) z h ∧ Seen f a (b*b^4) z h := by
  obtain ⟨u,⟨e,rfl,rfl,rfl⟩,rfl⟩ := c
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := m.moves u
  simpa only [map_mul,map_pow,map_commutatorElement] using
    And.intro (h₁.map e) (And.intro (h₂.map e) (And.intro (h₃.map e) (And.intro (h₄.map e) (h₅.map e))))

variable [Finite G]

theorem BMoves.reach (m : BMoves f) (c : Seen f a b z h) {x : G} (hx : Prime x) :
    Seen f a x z h := by
  obtain ⟨u,hu,he⟩ := c
  have hc : Nat.card (series G 1) = 128 := by rw [hu.shapeG.size];rfl
  obtain ⟨p,d,rfl,rfl,rfl⟩ := hu.frame
  let P (x : G) := Seen f a x p.z d.h
  have h₀ : P p.w := ⟨u,hu,he⟩
  have h₂ : Has P 2 := by
    rintro y hy
    have hc₁ := hy
    obtain ⟨v,hv,_⟩ := hc₁
    obtain ⟨q,_,rfl,rfl',_⟩ := hv.frame
    apply right (P:=P) (m.apply hy).2.1
    · rw [← rfl'];exact q.hr
    rw [← rfl'];exact q.nr
  have h₃ : Has P 3 := by
    intro y hy
    have hc₁ := hy
    obtain ⟨v,hv,_⟩ := hc₁
    obtain ⟨q,_,rfl,_⟩ := hv.frame
    exact right (P:=P) (m.apply hy).2.2.1 q.hs q.ns
  have h₄ : Has P 4 := by
    intro y hy
    have hc₁ := hy
    obtain ⟨v,hv,_⟩ := hc₁
    obtain ⟨q,_,rfl,hz,_⟩ := hv.frame
    have hh := (m.apply hy).2.2.2.1
    apply right (P:=P) hh
    · rw [← hz];exact q.s _ q.hr
    rw [← hz];exact q.nv
  have h₅ : Has P 5 := by
    intro y hy
    have hc₁ := hy
    obtain ⟨v,hv,_⟩ := hc₁
    obtain ⟨q,_,rfl,_⟩ := hv.frame
    exact right (P:=P) (m.apply hy).2.2.2.2 (w4 q).1
      (by rw [q.stop,Subgroup.mem_bot];exact (w4 q).2)
  have hy : x*p.w⁻¹ ∈ series G 1 := mul_mem hx.1 (inv_mem p.hw)
  by_cases hn : x*p.w⁻¹ ∈ series G 2
  · exact descend (P:=P) p h₂ h₃ h₄ h₅ h₀ hn
  obtain ⟨ax,bx⟩ := hx.axes p
  have ay := p.toAxes.a_mul hy p.hw
  have by' := p.toAxes.b_mul hy p.hw
  rw [inv_mul_cancel_right,ax,p.aw,add_zero] at ay
  rw [inv_mul_cancel_right,bx,p.bw] at by'
  have hyb : p.toAxes.b (x*p.w⁻¹) = 0 := add_right_cancel (by rw [zero_add,← by'])
  have hd := radical_coset p hc hy hn ay.symm hyb d.mem d.non d.a d.b
  have hm : x*(p.w*d.h)⁻¹ ∈ series G 2 := by
    have hw := series_antitone (by decide : 2 ≤ 3) (d.deep p.w)
    have e : x*(p.w*d.h)⁻¹ = (x*p.w⁻¹*d.h⁻¹) * ⁅d.h,p.w⁆ := by
      rw [commutatorElement_def];group
    rw [e]
    exact mul_mem hd hw
  exact descend (P:=P) p h₂ h₃ h₄ h₅ (m.apply h₀).1 hm

theorem BMoves.hold (m : BMoves f) (s : Same f) (u v : Param) (e : HoldZH u v) : f u = f v := by
  obtain ⟨k,hz,hh⟩ := e
  have hu : At u (k (baseB u)) (baseZ v) (baseH v) := ⟨k,rfl,hz,hh⟩
  exact s.apply (m.reach ⟨u,hu,rfl⟩ (prime v)) (home v)

end Steps
end Gruppen2048.Flat.V
