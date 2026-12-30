module

public import Gruppen2048.FlatOuter

/-! Die Gruppe des Faktorensystems und die markierten Isomorphismen.
Eine Markierung hält N und den Quotienten punktweise fest. -/

@[expose] public section

namespace Gruppen2048.Flat.Factor

open Binary Binary.Third
open Binary.Fourth.Flat (Normal normal_bil)

variable {N : Type} [Group N] {n : ℕ} {α : Vec n → MulAut N} (p q : Factor α)

structure Model (p : Factor α) where
  a : N
  v : Vec n

namespace Model

variable {p}

theorem ext {x y : Model p} (h : x.a = y.a) (h' : x.v = y.v) : x = y := by
  cases x
  cases y
  congr

def product (x y : Model p) : Model p := ⟨x.a * α x.v y.a * p.f x.v y.v,x.v+y.v⟩

instance : Group (Model p) where
  one := ⟨1,0⟩
  mul := product
  inv x := ⟨(p.f x.v x.v)⁻¹ * (α x.v x.a)⁻¹, x.v⟩
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    apply ext
    · simp only [product,map_mul,mul_assoc]
      rw [← mul_assoc (p.f x.v y.v),← p.cross,mul_assoc,p.assoc]
    · exact add_assoc _ _ _
  one_mul x := by
    change product ⟨1,0⟩ x = x
    simp [product,p.zero,p.left]
  mul_one x := by
    change product x ⟨1,0⟩ = x
    simp [product,p.right]
  inv_mul_cancel x := by
    apply ext
    · change (p.f x.v x.v)⁻¹ * (α x.v x.a)⁻¹ * (α x.v x.a) * p.f x.v x.v = 1
      group
    · exact Third.twice _

@[simp] theorem mul_a (x y : Model p) : (x*y).a = x.a * α x.v y.a * p.f x.v y.v := rfl
@[simp] theorem mul_v (x y : Model p) : (x*y).v = x.v + y.v := rfl

end Model

def base (a : N) : Model p := ⟨a,0⟩
def lift (x : Vec n) : Model p := ⟨1,x⟩

theorem transport (x : Vec n) (a : N) :
    p.lift x * p.base a = p.base (α x a) * p.lift x := by
  apply Model.ext <;> simp [base,lift,p.left,p.right]

theorem square (x : Vec n) : p.lift x * p.lift x = p.base (p.f x x) := by
  apply Model.ext <;> simp [base,lift,Third.twice]

def Marked : Prop := ∃ g : Model p ≃* Model q,
  (∀ a, g (p.base a) = q.base a) ∧ ∀ x, (g x).v = x.v

variable (b : Centre N)

include b in
theorem diagonal (h : p.Marked q) : ∀ x, p.f x x = q.f x x := by
  obtain ⟨g,hg,hv⟩ := h
  intro x
  let t := g (p.lift x)
  have ht : t.v = x := hv _
  have hc : ∀ a, Commute t.a a := by
    intro a
    obtain ⟨d,rfl⟩ := (α x).surjective a
    have hh := congrArg g (p.transport x d)
    rw [map_mul,map_mul,hg,hg] at hh
    change t * q.base d = q.base (α x d) * t at hh
    have he := congrArg Model.a hh
    change t.a * α x d = α x d * t.a
    simpa [base,ht,q.zero,q.left,q.right] using he
  obtain ⟨i,hi⟩ := b.full t.a hc
  have he := congrArg g (p.square x)
  rw [map_mul,hg] at he
  change t*t = q.base (p.f x x) at he
  have hh := congrArg Model.a he
  rw [Model.mul_a,ht,← hi,b.fixed,← b.plus,tensor_add_self,b.zero,one_mul] at hh
  exact hh.symm

include b in
theorem marked (h : ∀ x, p.f x x = q.f x x) : p.Marked q := by
  obtain ⟨c,hc,he⟩ := q.difference p b
  have hd (x) : c x x = 0 := by
    have ht := he x x
    rw [h] at ht
    apply b.inj
    rw [b.zero]
    exact (mul_left_cancel (ht.symm.trans (mul_one _).symm))
  have hz : Normal (fun _ _ : Vec n => 0) := ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨k,hk,hf⟩ := hc.split hz hd
  let e : Model p ≃ Model q := {
    toFun x := ⟨x.a * b.bit (k x.v),x.v⟩
    invFun y := ⟨y.a * (b.bit (k y.v))⁻¹,y.v⟩
    left_inv x := Model.ext (mul_inv_cancel_right _ _) rfl
    right_inv x := Model.ext (inv_mul_cancel_right _ _) rfl }
  have hm (x y) : e (x*y) = e x * e y := by
    apply Model.ext
    · change (x.a * α x.v y.a * p.f x.v y.v) * b.bit (k (x.v+y.v)) =
        (x.a*b.bit (k x.v)) * α x.v (y.a*b.bit (k y.v)) * q.f x.v y.v
      rw [map_mul,b.fixed,b.mix,he,mul_assoc (x.a * α x.v y.a),mul_assoc (q.f x.v y.v),← b.plus,hf,add_zero,
        ← (b.central _ (q.f x.v y.v)).eq]
      simp only [mul_assoc]
    · rfl
  refine ⟨⟨e,hm⟩,fun a => ?_,fun _ => rfl⟩
  apply Model.ext
  · change a * b.bit (k 0) = a
    rw [hk,b.zero,mul_one]
  · rfl

end Gruppen2048.Flat.Factor
