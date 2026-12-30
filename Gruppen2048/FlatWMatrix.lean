module
public import Gruppen2048.FlatWTag
public import Gruppen2048.FlatWGridProof

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open Bits
variable {i : Index} {p t : Triple i.N}

def Standard (e : p.M ≃* t.M) := ∀ a, e (p.inc a) = t.inc a

structure Matrix where
  x : Bits
  y : Bits
  z : Bits
  deriving DecidableEq

namespace Matrix
def ofIso (e : p.M ≃* t.M) : Matrix := ⟨proj t (e p.X),proj t (e p.Y),proj t (e p.Z)⟩
def mul (m : Matrix) (v : Bits) : Bits :=
  add (add (Fast.chooseVec m.x v.x) (Fast.chooseVec m.y v.y)) (Fast.chooseVec m.z v.z)

theorem tail_proj (p : Triple i.N) (l m n : Bool) :
    proj p (tailWord p.X p.Y p.Z l m n) = ⟨l,m,n⟩ := by
  simp only [tailWord,pr_mul,apply_ite (proj p),pr_x,pr_y,pr_z,pr_phi (one_mem _)]
  cases l <;> cases m <;> cases n <;> rfl

theorem on_element {e : p.M ≃* t.M} (he : Standard e) (x : p.M) :
    (ofIso e).mul (proj p x) = proj t (e x) := by
  obtain ⟨k,l,m,n,hx⟩ := p.all x
  have hh : x = p.inc k * tailWord p.X p.Y p.Z l m n := by
    simpa only [tailWord,mul_assoc] using hx
  have zero (u : Bits) : add O u = u := by simp [O,add]
  rw [hh,pr_mul,pr_base,tail_proj,zero,map_mul,he,pr_mul,pr_base,zero]
  simp only [tailWord,map_mul,apply_ite e,map_one,pr_mul,apply_ite (proj t),pr_phi (one_mem _)]
  rfl

theorem bij {e : p.M ≃* t.M} (he : Standard e) : Function.Bijective (ofIso e).mul := by
  have hh (v : Bits) : ∃ a : p.M, proj p a = v :=
    ⟨_,tail_proj p v.x v.y v.z⟩
  have hk : Standard e.symm := fun k => e.symm_apply_eq.mpr (he k).symm
  constructor
  · intro x y heq
    obtain ⟨a,rfl⟩ := hh x
    obtain ⟨b,rfl⟩ := hh y
    have hu := congrArg (ofIso e.symm).mul heq
    rwa [on_element he,on_element he,on_element hk,on_element hk,e.symm_apply_apply,e.symm_apply_apply] at hu
  intro v
  let a := tailWord t.X t.Y t.Z v.x v.y v.z
  exact ⟨proj p (e.symm a),by rw [on_element he,e.apply_symm_apply];exact tail_proj _ _ _ _⟩

def regular (m : Matrix) :=
  m.x ≠ O ∧ m.y ≠ O ∧ m.z ≠ O ∧ m.x ≠ m.y ∧ m.x ≠ m.z ∧ m.y ≠ m.z ∧
  (m.x.z = true ∨ m.y.z = true ∨ m.z.z = true)
instance (m : Matrix) : Decidable m.regular := by unfold regular;infer_instance

theorem reg {m : Matrix} (h : Function.Bijective m.mul) : m.regular := by
  have a : m.mul X = m.x := by simp [mul,X,Fast.chooseVec,add,O]
  have b : m.mul Y = m.y := by simp [mul,Y,Fast.chooseVec,add,O]
  have c : m.mul Z = m.z := by simp [mul,Z,Fast.chooseVec,add,O]
  have d : m.mul O = O := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← a,← d];exact h.1.ne (by decide)
  · rw [← b,← d];exact h.1.ne (by decide)
  · rw [← c,← d];exact h.1.ne (by decide)
  · rw [← a,← b];exact h.1.ne (by decide)
  · rw [← a,← c];exact h.1.ne (by decide)
  · rw [← b,← c];exact h.1.ne (by decide)
  by_contra! h'
  obtain ⟨v,hv⟩ := h.2 Z
  have hh := congrArg Bits.z hv
  simp [mul,Fast.chooseVec,add,apply_ite Bits.z,O,Z,h'.1,h'.2.1,h'.2.2] at hh

end Matrix
end Steps
end Gruppen2048.Flat.V
