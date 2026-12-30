module
public import Gruppen2048.FlatWOrder

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
variable {i : Index} {p : Triple i.N} {x y : p.M} {a b d : Addr i}

def Tagged (p : Triple i.N) (x : p.M) (a : Addr i) :=
  ∃ k ∈ i.phi, Carries p (p.inc k*x) (act a)

theorem present (h : Carries p x (act a)) : Tagged p x a :=
  ⟨1,one_mem _,by simpa using h⟩

theorem Tagged.prod (hx : Carries p x (act a)) (hy : Carries p y (act b))
    (h : Valid p) (hi : Active i) : Tagged p (x*y) (composeAt a b) := by
  have hh := products i hi
  exact ⟨_,comp_phi hh _ _,comp_carry hh hx hy (must_fill h hh hx hy)⟩

theorem Tagged.three {z : p.M} (hx : Carries p x (act a)) (hy : Carries p y (act b))
    (hz : Carries p z (act d)) (h : Valid p) (hi : Active i) :
    Tagged p (x*y*z) (composeAt (composeAt a b) d) := by
  obtain ⟨k,hk,h₁⟩ := Tagged.prod hx hy h hi
  obtain ⟨l,hl,h₂⟩ := Tagged.prod h₁ hz h hi
  exact ⟨l*k,mul_mem hl hk,by simpa only [map_mul,mul_assoc] using h₂⟩

theorem Tagged.unique (ht : Tagged p x a) (hi : Active i) {k : i.N} (hk : k ∈ i.phi)
    (hx : Carries p (p.inc k*x) (act b)) : a = b := by
  obtain ⟨l,hl,h⟩ := ht
  have he := h.twist (k*l⁻¹)
  rw [map_mul,map_inv,mul_assoc,inv_mul_cancel_left] at he
  apply act_inj
  refine Least.same (act_normal hi _).2.toLeast (act_normal hi _).2.toLeast (mul_mem hk (inv_mem hl)) ?_
  ext r
  exact p.inj (mul_right_cancel ((hx r).symm.trans (he r)))

theorem word_tag {n : Fin (grids i).size} (hi : Active i)
    (hp : Valid p) (hs : (Site.mk i hi n).Matches p)
    (l m r : Bool) (hn : Bits.mk l m r ≠ Bits.O) :
    ∃ a : Addr i, a.val = (tags i n.val).atVec ⟨l,m,r⟩ ∧
      Tagged p (tailWord p.X p.Y p.Z l m r) a := by
  let s := Site.mk i hi n
  have h₁ : Carries p p.X (act s.x) := by rw [← hs.1];exact p.own.one.push
  have h₂ : Carries p p.Y (act s.y) := by rw [← hs.2.1];exact p.own.two.push
  have h₃ : Carries p p.Z (act s.z) := by rw [← hs.2.2];exact p.own.three.push
  cases l <;> cases m <;> cases r <;> simp only [tailWord,Bool.false_eq_true,↓reduceIte,
    mul_one,one_mul]
  · exact (hn rfl).elim
  · exact ⟨_,rfl,present h₃⟩
  · exact ⟨_,rfl,present h₂⟩
  · exact ⟨_,rfl,Tagged.prod h₂ h₃ hp hi⟩
  · exact ⟨_,rfl,present h₁⟩
  · exact ⟨_,rfl,Tagged.prod h₁ h₃ hp hi⟩
  · exact ⟨_,rfl,Tagged.prod h₁ h₂ hp hi⟩
  exact ⟨_,rfl,Tagged.three h₁ h₂ h₃ hp hi⟩

end Steps
end Gruppen2048.Flat.V
