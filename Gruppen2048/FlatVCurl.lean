module
public import Gruppen2048.FlatVMove

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {G D : Type} [Group G] [Group D]

structure Tip (G : Type) [Group G] where
  w : G
  mem : w ∈ series G 1
  sq : w*w = 1
  central : ∀ x, w*x = x*w

namespace Tip
variable (t : Tip G)

def add (x : G) (s : Bool) := if s then x*t.w else x
@[simp] theorem no (x : G) : t.add x false = x := rfl
@[simp] theorem yes (x : G) : t.add x true = x*t.w := rfl
theorem twice (x : G) (s u : Bool) : t.add (t.add x s) u = t.add x (s ^^ u) := by
  cases s <;> cases u <;> simp [mul_assoc,t.sq]
theorem mul (x y : G) (s u : Bool) : t.add x s * t.add y u = t.add (x*y) (s ^^ u) := by
  cases s <;> cases u <;> simp only [no,yes,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true]
  · exact (mul_assoc _ _ _).symm
  · rw [mul_assoc,t.central,← mul_assoc]
  rw [← mul_assoc,mul_assoc x t.w y,t.central y,← mul_assoc,mul_assoc,t.sq,mul_one]
theorem in_one {x : G} (s) (h : x ∈ series G 1) : t.add x s ∈ series G 1 := by
  cases s
  · exact h
  exact mul_mem h t.mem
end Tip

structure Bil (G : Type) [Group G] where
  B : G → G → Bool
  left : ∀ x y z, B (x*y) z = (B x z ^^ B y z)
  right : ∀ x y z, B x (y*z) = (B x y ^^ B x z)
  nilL : ∀ {x}, x ∈ series G 1 → ∀ y, B x y = false
  nilR : ∀ {x}, x ∈ series G 1 → ∀ y, B y x = false

namespace Bil
variable (q : Bil G) (t : Tip G)

theorem left_add (x y : G) (s : Bool) : q.B (t.add x s) y = q.B x y := by
  cases s <;> simp [q.left,q.nilL t.mem]
theorem right_add (x y : G) (s : Bool) : q.B x (t.add y s) = q.B x y := by
  cases s <;> simp [q.right,q.nilR t.mem]

structure Spin (q : Bil G) (t : Tip G) where
  val : G

theorem Spin.ext {a b : q.Spin t} (h : a.val = b.val) : a = b := by cases a;cases b;congr

instance : Group (q.Spin t) where
  one := ⟨1⟩
  mul x y := ⟨t.add (x.val*y.val) (q.B x.val y.val)⟩
  inv x := ⟨t.add x.val⁻¹ (q.B x.val⁻¹ x.val)⟩
  mul_assoc x y z := by
    apply Spin.ext q t
    change t.add (t.add (x.val*y.val) _ * z.val) (q.B (t.add _ _) _) =
      t.add (x.val*t.add (y.val*z.val) _) (q.B _ (t.add _ _))
    rw [q.left_add,q.right_add,q.left,q.right,← t.no z.val] -- normalize the two central factors
    simp only [t.no]
    have h₁ (x y : G) (a : Bool) : t.add x a * y = t.add (x*y) a := by
      simpa using t.mul x y a false
    have h₂ (x y : G) (a : Bool) : x * t.add y a = t.add (x*y) a := by
      simpa using t.mul x y false a
    rw [h₁,h₂,t.twice,t.twice,mul_assoc]
    congr 1
    generalize q.B x.val y.val = a
    generalize q.B x.val z.val = b
    generalize q.B y.val z.val = c
    cases a <;> cases b <;> cases c <;> rfl
  one_mul x := by
    apply Spin.ext q t
    change t.add (1*x.val) (q.B 1 x.val) = _
    rw [one_mul,q.nilL (one_mem _),t.no]
  mul_one x := by
    apply Spin.ext q t
    change t.add (x.val*1) (q.B x.val 1) = _
    rw [mul_one,q.nilR (one_mem _),t.no]
  inv_mul_cancel x := by
    apply Spin.ext q t
    change t.add (t.add x.val⁻¹ _ * x.val) (q.B (t.add _ _) _) = 1
    have hm (a : Bool) : t.add x.val⁻¹ a * x.val = t.add 1 a := by
      simpa using t.mul x.val⁻¹ x.val a false
    rw [q.left_add,hm,t.twice,Bool.xor_self,t.no]

theorem times (x y : q.Spin t) : (x*y).val = t.add (x.val*y.val) (q.B x.val y.val) := rfl
def pull (e : D ≃* G) : Bil D where
  B x y := q.B (e x) (e y)
  left x y z := by rw [map_mul,q.left]
  right x y z := by rw [map_mul,q.right]
  nilL h y := q.nilL ((mem_e e _ _).mpr h) _
  nilR h y := q.nilR ((mem_e e _ _).mpr h) _

def lift (s : Tip D) (e : D ≃* G) (hw : e s.w = t.w) :
    (q.pull e).Spin s ≃* q.Spin t where
  toFun x := ⟨e x.val⟩
  invFun x := ⟨e.symm x.val⟩
  left_inv x := Spin.ext _ _ (e.symm_apply_apply _)
  right_inv x := Spin.ext _ _ (e.apply_symm_apply _)
  map_mul' x y := by
    apply Spin.ext q t
    change e (s.add (x.val*y.val) (q.B (e x.val) (e y.val))) =
      t.add (e x.val*e y.val) (q.B (e x.val) (e y.val))
    simp [Tip.add,apply_ite (⇑e),map_mul,hw]
end Bil
end Gruppen2048.Flat.V
