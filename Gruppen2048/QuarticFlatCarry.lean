module

public import Gruppen2048.QuarticFlatReadout

/-! The carry cocycle of the dihedral extension with rotation order eight. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

namespace Carry

abbrev Bits := F × F × F

def low (x y : Bits) : F := (x.1 + x.2.1) * y.1

def product (x y : Bits) : Bits :=
  (x.1 + y.1,x.2.1 + y.2.1,x.2.2 + y.2.2 + low x y)

def bit (x y : Bits) : F :=
  x.2.1 * y.2.2 + x.2.1 * low x y + x.2.2 * y.2.2 + (x.2.2 + y.2.2) * low x y

set_option maxHeartbeats 5000000 in
theorem assoc : ∀ x y z, bit x y + bit (product x y) z = bit y z + bit x (product y z) :=
  by decide +kernel

theorem left : ∀ x, bit (0,0,0) x = 0 := by decide +kernel

theorem right : ∀ x, bit x (0,0,0) = 0 := by decide +kernel

theorem mixed : ∀ u v : F, ∀ x : Bits,
    bit (0,0,u) (0,0,v) = u*v ∧ bit (0,0,u) x + bit x (0,0,u) = u*x.2.1 := by decide +kernel

end Carry

variable {d e : ℕ} {a : Base d e}

def smallRow (m n : Covec d) (x y : Vec d) := (m x + n x) * m y

theorem small_normal (m n : Covec d) : Normal (smallRow m n) := by
  apply normal_bil
  · intro x y z
    unfold smallRow
    rw [map_add,map_add,add_add_add_comm,add_mul]
  · intro x y z
    unfold smallRow
    rw [map_add,mul_add]

theorem high_cocycle (a : Base d e) (l : Covec e) (m n : Covec d)
    (hd : ∀ v, a.C v = 0 → l (quad a.S v) = m v * m v + n v * m v) :
    ∃ j, a.Law j ∧
      (∀ u v, j (firstFactor a.S u) (firstFactor a.S v) = l u * l v) ∧
      ∀ r x, a.c x = 0 → a.mix j r x = l r * n x.2 := by
  obtain ⟨b⟩ := a.readout l (small_normal m n) (fun v hv => by
    rw [hd v hv,smallRow,add_mul])
  let p : a.Q → Carry.Bits := fun x => (m x.2,n x.2,b.u x)
  have h0 : p 1 = (0,0,0) := by
    change (m 0,n 0,b.u 1) = _
    rw [map_zero,map_zero,b.one]
  have hm (x y) (hx : a.c x = 0) (hy : a.c y = 0) : p (x*y) = Carry.product (p x) (p y) := by
    change (m (x.2+y.2),n (x.2+y.2),b.u (x*y)) = _
    rw [map_add,map_add,b.mul x y hx hy]; rfl
  have he (r) : p (firstFactor a.S r) = (0,0,l r) := by
    change (m 0,n 0,b.u (firstFactor a.S r)) = _
    rw [map_zero,map_zero,b.middle]
  refine ⟨fun x y => Carry.bit (p x) (p y),⟨fun x _ => ?_,fun x _ => ?_,?_⟩,
    fun u v => ?_,fun r x hx => ?_⟩
  · dsimp only; rw [h0,Carry.left]
  · dsimp only; rw [h0,Carry.right]
  · intro x y z hx hy hz
    dsimp only
    rw [hm _ _ hx hy,hm _ _ hy hz,Carry.assoc]
  · dsimp only
    rw [he,he]
    exact (Carry.mixed _ _ (p 1)).1
  · simp only [mix,skewBit,he]
    exact (Carry.mixed _ 0 (p x)).2

end Gruppen2048.Binary.Fourth.Flat.Base
