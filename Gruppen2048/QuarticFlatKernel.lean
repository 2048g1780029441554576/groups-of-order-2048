module

public import Gruppen2048.QuarticFlatAction
public import Gruppen2048.QuarticPlane

/-! The inverse image of the kernel of the character in the flat
case. The two central coordinates record the second and third terms
of the exponent-two series. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third

variable {n : ℕ} (a : Point n)

def plane (x y : Vec 2) : F :=
  x 0 * y 1 + (1+a.r 1) * x 0 * y 0 + (1+a.r 0) * x 1 * y 1

def polar (x y : Vec 2) : F := a.plane x y + a.plane y x

def level (x y : Vec n) : F := toField (bil (columns a.q.val) x y)

theorem level_diag (x : Vec n) : a.level x x = toField (a.q.val x) :=
  congrArg toField (congrFun (reconstruct _ a.q.property.1 a.q.property.2) x)

theorem plane_left (x y z) : a.plane (x+y) z = a.plane x z + a.plane y z := by
  simp only [plane,Pi.add_apply,add_mul,mul_add]
  abel

theorem plane_right (x y z) : a.plane x (y+z) = a.plane x y + a.plane x z := by
  simp only [plane,Pi.add_apply,mul_add]
  abel

theorem polar_eq (x y : Vec 2) : a.polar x y = x 0 * y 1 + x 1 * y 0 := by
  simp only [polar,plane]
  ring_nf
  simp [show (2 : F) = 0 from by decide +kernel]

theorem polar_diag (x : Vec 2) : a.polar x x = 0 := tensor_add_self _

theorem level_left (x y z) : a.level (x+y) z = a.level x z + a.level y z := by
  simp only [level,bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib,map_add]

theorem level_right (x y z) : a.level x (y+z) = a.level x y + a.level x z := by
  simp only [level,bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib,map_add]

structure Kernel (a : Point n) where
  x : Vec n
  w : Vec 2
  z : F
  t : F

namespace Kernel

variable {a}

theorem ext {u v : a.Kernel} (hx : u.x = v.x) (hw : u.w = v.w)
    (hz : u.z = v.z) (ht : u.t = v.t) : u = v := by
  cases u
  cases v
  congr

def product (u v : a.Kernel) : a.Kernel :=
  ⟨u.x+v.x,u.w+v.w,u.z+v.z + a.polar (a.p u.x) v.w + a.plane (a.p u.x) (a.p v.x),
    u.t+v.t + a.plane u.w v.w + a.level u.x v.x⟩

instance : Group a.Kernel where
  one := ⟨0,0,0,0⟩
  mul := product
  inv u := ⟨u.x,u.w,-u.z - a.polar (a.p u.x) u.w - a.plane (a.p u.x) (a.p u.x),
    -u.t - a.plane u.w u.w - a.level u.x u.x⟩
  mul_assoc u v w := by
    change product (product u v) w = product u (product v w)
    apply ext <;> simp only [product,polar,map_add,plane_left,plane_right,level_left,level_right] <;> abel
  one_mul u := by
    change product ⟨0,0,0,0⟩ u = u
    simp [product,polar,plane,level,bil]
  mul_one u := by
    change product u ⟨0,0,0,0⟩ = u
    simp [product,polar,plane,level,bil]
  inv_mul_cancel u := by
    apply ext
    · exact twice _
    · exact twice _
    · change -u.z - _ - _ + u.z + _ + _ = 0
      abel
    · change -u.t - _ - _ + u.t + _ + _ = 0
      abel

variable (a)

def coords : a.Kernel ≃ Vec n × Vec 2 × F × F where
  toFun u := (u.x,u.w,u.z,u.t)
  invFun v := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card : Nat.card a.Kernel = 2^(n+4) := by
  rw [Nat.card_congr (coords a),Nat.card_prod,Nat.card_prod,Nat.card_prod,
    carrier_card_vec,carrier_card_vec,Nat.card_zmod,pow_add]
  rfl

end Kernel

end Gruppen2048.Binary.Fourth.Flat.Point
