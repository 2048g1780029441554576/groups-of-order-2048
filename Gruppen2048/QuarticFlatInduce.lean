module

public import Gruppen2048.QuarticFlatBase

/-! Induce a scalar cocycle from the character kernel to two permuted coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {G H : Type} [Group G] [Group H]

structure Weights (a : Base d e) where
  w : F → a.Q
  one : w 0 = 1
  val : ∀ t, a.c (w t) = t

namespace Weights

variable (r : Weights a)

def step (t : F) (x : a.Q) := r.w t * x * (r.w (t+a.c x))⁻¹

theorem inner (t x) : a.c (r.step t x) = 0 := by
  rw [step,a.mul,a.mul,a.inv,r.val,r.val,tensor_add_self]

theorem trivial (t) : r.step t 1 = 1 := by rw [step,a.one,add_zero,mul_one,mul_inv_cancel]

theorem zero {x} (hx : a.c x = 0) : r.step 0 x = x := by
  rw [step,hx,zero_add,r.one,one_mul,inv_one,mul_one]

theorem product (t x y) : r.step t x * r.step (t+a.c x) y = r.step t (x*y) := by
  simp only [step,a.mul,mul_assoc,inv_mul_cancel_left,add_assoc]

end Weights

structure Recipe (a : Base d e) extends Weights a where
  j : a.Q → a.Q → F
  law : a.Law j

namespace Recipe

variable (m : Recipe a)

def cost (x y : a.Q) (t : F) := m.j (m.step t x) (m.step (t+a.c x) y)

theorem left (x t) : m.cost 1 x t = 0 := by
  rw [cost,m.trivial,m.law.1 _ (m.inner _ _)]

theorem right (x t) : m.cost x 1 t = 0 := by
  rw [cost,m.trivial,m.law.2.1 _ (m.inner _ _)]

theorem assoc (x y z t) :
    m.cost x y t + m.cost (x*y) z t = m.cost y z (t+a.c x) + m.cost x (y*z) t := by
  have he := m.law.2.2 _ _ _ (m.inner t x) (m.inner (t+a.c x) y) (m.inner (t+a.c x+a.c y) z)
  rw [m.product,m.product] at he
  simpa only [cost,a.mul,add_assoc] using he

structure Model (m : Recipe a) where
  x : a.Q
  u : F → F

namespace Model

variable {m}

theorem ext {x y : m.Model} (hx : x.x = y.x) (hu : ∀ t, x.u t = y.u t) : x = y := by
  cases x; cases y; congr; exact funext hu

def product (x y : m.Model) : m.Model :=
  ⟨x.x*y.x,fun t => x.u t + y.u (t+a.c x.x) + m.cost x.x y.x t⟩

instance : Group m.Model where
  one := ⟨1,0⟩
  mul := product
  inv x := ⟨x.x⁻¹,fun t => -x.u (t+a.c x.x⁻¹) - m.cost x.x⁻¹ x.x t⟩
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    refine ext (mul_assoc _ _ _) (fun t => ?_)
    simp only [product,a.mul,add_assoc]
    linear_combination m.assoc x.x y.x z.x t
  one_mul x := by
    change product ⟨1,0⟩ x = x
    simp [product,a.one,m.left]
  mul_one x := by
    change product x ⟨1,0⟩ = x
    simp [product,m.right]
  inv_mul_cancel x := by
    refine ext (inv_mul_cancel x.x) fun t => ?_
    change -x.u (t+a.c x.x⁻¹) - m.cost x.x⁻¹ x.x t + x.u (t+a.c x.x⁻¹) + m.cost x.x⁻¹ x.x t = 0
    abel

instance : Finite m.Model :=
  Finite.of_injective (fun x : m.Model => (x.x,x.u)) fun _ _ h =>
    ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))

end Model

def projection : Projection a m.Model where
  p := { toFun := Model.x, map_one' := rfl, map_mul' := fun _ _ => rfl }
  surj x := ⟨⟨x,0⟩,rfl⟩
  z i j := ⟨1,fun t => j + t*i⟩
  ker _ _ := rfl
  cover u h := by
    refine ⟨u.u 0 + u.u 1,u.u 0,Model.ext h (fun t => ?_)⟩
    change u.u t = u.u 0 + t * (u.u 0 + u.u 1)
    rcases scalar_cases t with rfl|rfl <;> simp [← add_assoc,tensor_add_self]
  inj := by
    intro i j k t h
    have h0 := congrArg (fun x : m.Model => x.u 0) h
    have h1 := congrArg (fun x : m.Model => x.u 1) h
    simp only [zero_mul,one_mul,add_zero] at h0 h1
    rw [h0] at h1
    exact ⟨add_left_cancel h1,h0⟩
  add i j k t := by
    change Model.product _ _ = _
    apply Model.ext (one_mul _)
    intro v
    simp only [Model.product,m.left,a.one,add_zero,mul_add]
    abel
  flip x i j := by
    change Model.product _ _ = Model.product _ _
    apply Model.ext ((mul_one _).trans (one_mul _).symm)
    intro v
    simp only [Model.product,m.left,m.right,a.one,add_zero,add_mul]
    abel

theorem reads : Nonempty (Reads m.projection m.j) := by
  refine ⟨⟨fun x => ⟨x,0⟩,rfl,fun _ => rfl,fun x y hx hy => ?_⟩⟩
  refine ⟨m.cost x y 1 + m.j x y,Model.ext (one_mul _).symm (fun t => ?_)⟩
  change 0 + 0 + m.cost x y t = m.j x y + t * (m.cost x y 1 + m.j x y) + 0 + m.cost 1 (x*y) t
  simp only [m.left,zero_add,add_zero]
  rcases scalar_cases t with rfl|rfl
  · rw [zero_mul,add_zero,cost,hx,zero_add,m.zero hx,m.zero hy]
  · rw [one_mul,add_comm (m.cost _ _ _),← add_assoc,tensor_add_self,zero_add]

end Gruppen2048.Binary.Fourth.Flat.Base.Recipe
