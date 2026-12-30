module

public import Gruppen2048.FlatQuadratic

/-! Jeder normierte Schnitt eines elementarabelschen Quotienten liefert
ein Faktorensystem. Die Koordinaten geben einen Gruppenisomorphismus. -/

@[expose] public section

namespace Gruppen2048.Flat

open Binary

variable {G : Type} [Group G] {d : ℕ}

structure Chart (N : Subgroup G) (d : ℕ) where
  proj : G →* V d
  ker : proj.ker = N
  s : Vec d → G
  zero : s 0 = 1
  lift : ∀ x, proj (s x) = Multiplicative.ofAdd x

namespace Chart

variable {N : Subgroup G} (c : Chart N d)

theorem member {x : G} : x ∈ N ↔ c.proj x = 1 := by
  exact (show x ∈ N ↔ x ∈ c.proj.ker by rw [c.ker]).trans MonoidHom.mem_ker

def f (x y : Vec d) : N :=
  ⟨c.s x*c.s y*(c.s (x+y))⁻¹, by
    rw [c.member,map_mul,map_mul,map_inv,c.lift,c.lift,c.lift]
    exact mul_inv_cancel _⟩

variable [N.Normal]

def action (x : Vec d) : MulAut N := MulAut.conjNormal (c.s x)

theorem action_val (x : Vec d) (a : N) : (c.action x a).val = c.s x * a.val * (c.s x)⁻¹ := rfl

def factor : Factor c.action where
  f := c.f
  left x := by
    apply Subtype.ext
    simp [f,c.zero]
  right x := by
    apply Subtype.ext
    simp [f,c.zero]
  cross x y a := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul,action_val,f]
    group
  assoc x y z := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul,action_val,f,add_assoc]
    group

def decode (x : c.factor.Model) : G := x.a.val * c.s x.v

theorem proj_decode (x : c.factor.Model) :
    c.proj (c.decode x) = Multiplicative.ofAdd x.v := by
  have ha := x.a.property
  rw [c.member] at ha
  rw [decode,map_mul,ha,c.lift,one_mul]

theorem decode_bij : Function.Bijective c.decode := by
  constructor
  · intro x y he
    have hv := Multiplicative.ofAdd.injective
      ((c.proj_decode x).symm.trans ((congrArg c.proj he).trans (c.proj_decode y)))
    apply Factor.Model.ext _ hv
    rw [decode,decode,hv] at he
    exact Subtype.ext (mul_right_cancel he)
  · intro g
    let x := (c.proj g).toAdd
    have hm : g*(c.s x)⁻¹ ∈ N := by
      rw [c.member,map_mul,map_inv,c.lift]
      exact mul_inv_cancel _
    exact ⟨⟨⟨_,hm⟩,x⟩,inv_mul_cancel_right _ _⟩

noncomputable def iso : c.factor.Model ≃* G where
  toEquiv := Equiv.ofBijective c.decode c.decode_bij
  map_mul' x y := by
    change c.decode (x*y) = c.decode x * c.decode y
    simp only [decode,Factor.Model.mul_a,Factor.Model.mul_v,Subgroup.coe_mul,
      show c.factor.f = c.f from rfl,action_val,f]
    group

end Chart
end Gruppen2048.Flat
