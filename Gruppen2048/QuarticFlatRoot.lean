module

public import Gruppen2048.QuarticFlatDefect

/-! A scalar cocycle together with its radical coordinate and the change of that coordinate under the lift. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {g : BasisChange d}
    {B : BasisChange e} {L : Covec e}

structure Root (b : Pattern a) (g : BasisChange d) (L : Covec e) where
  f : Vec d → Vec d → F
  u : Readout a L f
  t : Vec d → F
  comp : b.Compensates g f t
  k : a.Q → a.Q → F
  law : a.Law k
  diag : ∀ x, a.c x = 0 → k x x = (b.c b.r b.r + b.n x.2) * u.u x
  mark : ∀ x, a.c x = 0 → a.mix k b.r x = b.n x.2

theorem Stable.root (s : b.Stable g B) (hl : L b.r = 1) : Nonempty (b.Root g L) := by
  rcases b.replace_allowed hl with ⟨hs,hn|hq⟩|⟨hs,m,hm⟩
  · obtain ⟨t,ht⟩ := s.free_comp L hs hn
    let u : Readout a L (fun v w => L (cross a.S v w)) :=
      ⟨fun x => L x.1,fun _ => rfl,fun x y _ _ => by
        change L (x.1+y.1+cross a.S x.2 y.2) = _
        rw [map_add,map_add]⟩
    refine ⟨⟨_,u,t,ht,fun _ _ => 0,⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,
      fun x hx => ?_,fun x hx => ?_⟩⟩
    · rw [hs,hn _ hx,zero_add,zero_mul]
    simp [mix,skewBit,hn _ hx]
  · obtain ⟨u⟩ := a.readout_free L hq
    have hc : b.Compensates g (fun _ _ => 0) 0 :=
      ⟨rfl,fun x _ => mul_zero _,fun _ _ _ _ => by simp⟩
    have h := a.product_law u.u (fun x => b.n x.2) u.one (map_zero b.n)
      (fun _ _ hx hy => u.add hx hy) (fun _ _ _ _ => map_add b.n _ _)
    refine ⟨⟨_,u,0,hc,_,h,fun x _ => ?_,fun x _ => ?_⟩⟩
    · rw [hs,zero_add,mul_comm]
    change u.u (firstFactor a.S b.r) * b.n x.2 + u.u x * b.n 0 = _
    rw [u.middle,hl,one_mul,map_zero,mul_zero,add_zero]
  · obtain ⟨t,ht⟩ := s.small_comp hs hm
    obtain ⟨u⟩ := a.readout L (small_normal m b.n) (fun v hv => by
      rw [hm v hv,smallRow,add_mul])
    let p : a.Q → Carry.Bits := fun x => (m x.2,b.n x.2,u.u x)
    have h0 : p 1 = (0,0,0) := by
      change (m 0,b.n 0,u.u 1) = _
      rw [map_zero,map_zero,u.one]
    have hmul (x y) (hx : a.c x = 0) (hy : a.c y = 0) : p (x*y) = Carry.product (p x) (p y) := by
      change (m (x.2+y.2),b.n (x.2+y.2),u.u (x*y)) = _
      rw [map_add,map_add,u.mul x y hx hy]; rfl
    have he : p (firstFactor a.S b.r) = (0,0,1) := by
      change (m 0,b.n 0,u.u (firstFactor a.S b.r)) = _
      rw [map_zero,map_zero,u.middle,hl]
    refine ⟨⟨_,u,t,ht,fun x y => Carry.bit (p x) (p y),⟨fun x _ => ?_,fun x _ => ?_,?_⟩,
      fun x _ => ?_,fun x _ => ?_⟩⟩
    · dsimp only; rw [h0,Carry.left]
    · dsimp only; rw [h0,Carry.right]
    · intro x y z hx hy hz
      dsimp only
      rw [hmul _ _ hx hy,hmul _ _ hy hz,Carry.assoc]
    · have hbit : ∀ v : Carry.Bits, Carry.bit v v = (1 + v.2.1)*v.2.2 := by decide +kernel
      rw [hs]; exact hbit (p x)
    · simp only [mix,skewBit,he]
      exact (Carry.mixed 1 0 (p x)).2.trans (one_mul _)

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
