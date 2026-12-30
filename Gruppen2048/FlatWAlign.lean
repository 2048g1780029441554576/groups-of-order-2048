module
public import Gruppen2048.FlatWColumn

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open Bits
variable {i : Index} {p t : Triple i.N} {e : p.M ≃* t.M} {u v : Param}

theorem Shows.bounds {a b : Tags} {m : Matrix} (h : Shows a b m)
    (ha : a.good) (hb : b.good) (hm : m.regular) :
    b.x ≤ a.x ∧ b.y ≤ a.y ∧ b.z ≤ a.z := by
  obtain ⟨rx,ry,rz,rxy,_,_,last⟩ := hm
  obtain ⟨x₁,x₂,x₃,_⟩ := Tags.limits hb m.x rx
  obtain ⟨_,y₂,y₃,_⟩ := Tags.limits hb m.y ry
  have z₃ := (Tags.limits hb m.z rz).2.2.1
  obtain ⟨ex,ey,ez⟩ := h
  have hxy : a.x ≤ a.y := by unfold Tags.good at ha;omega
  have hyz : a.y ≤ a.z := by unfold Tags.good at ha;omega
  refine ⟨ex ▸ x₁,?_,?_⟩
  · by_cases hx : m.x = X
    · have h' := y₂ (by rw [← hx];exact rxy.symm)
      omega
    have := x₂ hx
    omega
  rcases last with h'|h'|h'
  · have := x₃ h';omega
  · have := y₃ h';omega
  have := z₃ h';omega

theorem Standard.index (he : Standard e) {j n : Fin (grids i).size} (hi : Active i)
    (hp : Valid p) (hs : (Site.mk i hi j).Matches p)
    (ht : Valid t) (hk : (Site.mk i hi n).Matches t) : j = n := by
  have hf : Standard e.symm := fun a => e.symm_apply_eq.mpr (he a).symm
  have a := (distinct_all i hi j).1
  have b := (distinct_all i hi n).1
  obtain ⟨a₁,a₂,a₃⟩ := (he.shows hi hs ht hk).bounds a b (Matrix.reg (Matrix.bij he))
  obtain ⟨b₁,b₂,b₃⟩ := (hf.shows hi hk hp hs).bounds b a (Matrix.reg (Matrix.bij hf))
  apply id_inj hi
  unfold Tags.id
  omega

def Aligned (e : GroupOf u ≃* GroupOf v) :=
  e (baseB u) = baseB v ∧ e (baseZ u) = baseZ v ∧ e (baseH u) = baseH v

theorem Aligned.trans {w : Param} {e : GroupOf u ≃* GroupOf v} {d : GroupOf v ≃* GroupOf w}
    (h : Aligned e) (g : Aligned d) : Aligned (e.trans d) :=
  ⟨(congrArg d h.1).trans g.1,(congrArg d h.2.1).trans g.2.1,
    (congrArg d h.2.2).trans g.2.2⟩

theorem aligned_standard (e : p.M ≃* t.M)
    (hb : e (p.inc i.b) = t.inc i.b) (hz : e (p.inc i.Z) = t.inc i.Z)
    (hh : e (p.inc i.H) = t.inc i.H) : Standard e := by
  have h := Images.determine (f:=e.toMonoidHom.comp p.inc) (g:=t.inc) hb hz hh
  exact fun a => DFunLike.congr_fun h a

theorem Aligned.site {e : GroupOf u ≃* GroupOf v} (h : Aligned e) : u.1.s = v.1.s := by
  have hi := same_index e h.1 h.2.1 h.2.2
  obtain ⟨⟨⟨i,ha,j⟩,a,ea,ca⟩,b⟩ := u
  obtain ⟨⟨⟨k,hk,n⟩,x,ex,cx⟩,y⟩ := v
  change i = k at hi
  subst k
  let r : Point := ⟨⟨i,ha,j⟩,a,ea,ca⟩
  let s : Point := ⟨⟨i,hk,n⟩,x,ex,cx⟩
  have he : Standard (p:=r.model b) (t:=s.model y) e :=
    aligned_standard _ h.1 h.2.1 h.2.2
  have hn := he.index ha (r.valid b) (r.fitsSite b) (s.valid y) (s.fitsSite y)
  exact congrArg (Site.mk i ha) hn

#print axioms Aligned.site
end Steps
end Gruppen2048.Flat.V
