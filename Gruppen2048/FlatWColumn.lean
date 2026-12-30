module
public import Gruppen2048.FlatWMatrix

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open Bits LastPair ThirdSingle
variable {i : Index} {p t : Triple i.N} {e : p.M ≃* t.M} {d : Addr i}

theorem Standard.stamp (he : Standard e) {x : p.M} {s : Step i.N}
    (h : Stamp p.inc x s) : Stamp t.inc (e x) s := by
  refine ⟨?_,fun a => ?_⟩
  · rw [← map_mul,h.sq,he]
  rw [← he,← he,← map_mul,h.push,map_mul]

theorem low_form {n : Fin (grids i).size} (hi : Active i) (hp : Valid p)
    (hs : (Site.mk i hi n).Matches p) {s : Step i.N} {x : p.M}
    (hx : Stamp p.inc x s) (hd : s.α = act d) :
    ∃ k ∈ i.phi, x = p.inc k * tailWord p.X p.Y p.Z (proj p x).x (proj p x).y (proj p x).z := by
  obtain ⟨f,_,_,hb,hz,_⟩ := hp.scene
  obtain ⟨k,l,m,r,hh⟩ := p.all x
  have ee : x = p.inc k * tailWord p.X p.Y p.Z l m r := by
    simpa only [tailWord,mul_assoc] using hh
  have hv : proj p x = ⟨l,m,r⟩ := by
    rw [ee,pr_mul,pr_base,Matrix.tail_proj];simp [add,O]
  refine ⟨k,?_,by rw [hv];exact ee⟩
  have az : f.toAxes.A 1 = 0 := by rw [Axes.A,commutatorElement_one_right,bit_identity]
  have ha := (signs hp hi f hb hz hx hd).1
  have ha₁ := (signs hp hi f hb hz p.own.one hs.1).1
  have ha₂ := (signs hp hi f hb hz p.own.two hs.2.1).1
  have ha₃ := (signs hp hi f hb hz p.own.three hs.2.2).1
  rw [ee] at ha
  simp only [tailWord,Axes.A_mul,apply_ite f.toAxes.A,ha₁,ha₂,ha₃,az,ite_self,add_zero] at ha
  change Index.odd k = false
  cases ho : Index.odd k
  · rfl
  have hm : p.inc k * f.z ∈ series p.M 1 := by
    rw [hz,← map_mul,hp.one]
    change Index.odd _ = false
    rw [Index.odd_mulN,ho,Index.hz];rfl
  have he : f.toAxes.A (p.inc k * f.z) = 0 := bit_zero.mpr (br_first f.hu hm)
  rw [Axes.A_mul,ha,f.toAxes.A_z,zero_add] at he
  exact (one_ne_zero he).elim

theorem col_tag {n : Fin (grids i).size} (hi : Active i) (hp : Valid p)
    (hs : (Site.mk i hi n).Matches p) {s : Step i.N} {x : p.M}
    (hx : Stamp p.inc x s) (hd : s.α = act d) (ho : proj p x ≠ O) :
    (tags i n.val).atVec (proj p x) = d.val := by
  obtain ⟨k,hk,h⟩ := low_form hi hp hs hx hd
  obtain ⟨a,ha,ht⟩ := word_tag hi hp hs (proj p x).x (proj p x).y (proj p x).z ho
  have hc : Carries p x (act d) := by rw [← hd];exact hx.push
  rw [← ha,ht.unique hi hk (h ▸ hc : Carries p (p.inc k * tailWord p.X p.Y p.Z
    (proj p x).x (proj p x).y (proj p x).z) (act d))]

def Shows (a b : Tags) (m : Matrix) :=
  b.atVec m.x = a.x ∧ b.atVec m.y = a.y ∧ b.atVec m.z = a.z

theorem Standard.shows (he : Standard e) {j n : Fin (grids i).size} (hi : Active i)
    (hs : (Site.mk i hi j).Matches p) (ht : Valid t) (hk : (Site.mk i hi n).Matches t) :
    Shows (tags i j.val) (tags i n.val) (Matrix.ofIso e) := by
  have hr := Matrix.reg (Matrix.bij he)
  exact ⟨col_tag hi ht hk (he.stamp p.own.one) hs.1 hr.1,
    col_tag hi ht hk (he.stamp p.own.two) hs.2.1 hr.2.1,
    col_tag hi ht hk (he.stamp p.own.three) hs.2.2 hr.2.2.1⟩

end Steps
end Gruppen2048.Flat.V
