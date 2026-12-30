module

public import Gruppen2048.QuarticFlatManyNormal

/-! Recover the scalar cocycle from a normalized lift and its carry coordinate. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}
    {s : Covec e} {n : Vec d →ₗ[F] Covec e}

namespace Lift

variable (b : Lift a s n)

def carry (s : Covec e) (x y : a.Q) :=
  s x.1 * s y.1 + (s x.1 + s y.1) * s (cross a.S x.2 y.2)

def coc (x y : a.Q) :=
  b.q.read (b.t x.2 y.2) + n x.2 y.1 + carry (s := s) x y

theorem error (x y z : Vec d) (hx : a.C x = 0) (hy : a.C y = 0) (hz : a.C z = 0) :
    b.q.read (b.t x y) + b.q.read (b.t (x+y) z) +
      s (cross a.S x y) * s (cross a.S (x+y) z) =
    b.q.read (b.t y z) + b.q.read (b.t x (y+z)) +
      s (cross a.S y z) * s (cross a.S x (y+z)) + n x (cross a.S y z) := by
  have hh := congrArg b.q.read (b.assoc _ _ _ hx hy hz)
  rw [b.q.inc_add,b.q.add,b.q.add,b.proj _ _ hx hy,b.proj _ _ (by rw [map_add,hx,hy,zero_add]) hz,
    b.proj _ _ hy hz,b.proj _ _ hx (by rw [map_add,hy,hz,zero_add]),toField_from] at hh
  exact hh

theorem law : a.Law b.coc := by
  refine ⟨fun x _ => ?_,fun x _ => ?_,fun x y z hx hy hz => ?_⟩
  · change b.q.read (b.t 0 x.2) + n 0 x.1 +
      (s 0 * s x.1 + (s 0 + s x.1) * s (cross a.S 0 x.2)) = 0
    simp [b.left,b.q.zero,cross]
  · change b.q.read (b.t x.2 0) + n x.2 0 +
      (s x.1 * s 0 + (s x.1 + s 0) * s (cross a.S x.2 0)) = 0
    simp [b.right,b.q.zero,cross]
  have hh := b.error _ _ _ hx hy hz
  have hm (u v : a.Q) : (u*v).1 = u.1 + v.1 + cross a.S u.2 v.2 := rfl
  have ht (u v : a.Q) : (u*v).2 = u.2 + v.2 := rfl
  simp only [coc,carry,hm,ht,cross_split_left,cross_split_right,map_add,LinearMap.add_apply] at hh ⊢
  linear_combination (norm := ring_nf) hh

theorem middle (w v : Vec e) :
    b.coc (firstFactor a.S w) (firstFactor a.S v) = s w * s v := by
  change b.q.read (b.t 0 0) + n 0 v +
    (s w * s v + (s w + s v) * s (cross a.S 0 0)) = _
  simp [b.left,b.q.zero,cross]

theorem diagonal (x : a.Q) :
    b.coc x x = b.q.read (b.t x.2 x.2) + n x.2 x.1 + s x.1 := by
  rw [coc,carry,Single.scalar_square,tensor_add_self,zero_mul,add_zero]

theorem mixed (r) (x : a.Q) : a.mix b.coc r x = n x.2 r := by
  change (b.q.read (b.t 0 x.2) + n 0 x.1 +
      (s r * s x.1 + (s r + s x.1) * s (cross a.S 0 x.2))) +
    (b.q.read (b.t x.2 0) + n x.2 r +
      (s x.1 * s r + (s x.1 + s r) * s (cross a.S x.2 0))) = _
  simp only [b.left,b.right,b.q.zero,map_zero,LinearMap.zero_apply,cross,Pi.zero_apply,
    zero_mul,mul_zero,zero_smul,Finset.sum_const_zero,add_zero,zero_add]
  rw [mul_comm (s r),add_comm (n _ _),← add_assoc,tensor_add_self,zero_add]

end Lift

end Gruppen2048.Binary.Fourth.Flat.Base.Many
