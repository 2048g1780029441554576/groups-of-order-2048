module

public import Gruppen2048.QuarticFlatRoot

/-! A choice of coordinates in which the diagonal is a quadratic form plus the mixed radical term. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {g : BasisChange d}
    {B : BasisChange e} {L : Covec e}

structure Origin (R : b.Root g L) where
  j : a.Q → a.Q → F
  good : b.Realizes j
  W : a.Q → Vec e
  middle : ∀ w, W (firstFactor a.S w) = w
  mul : ∀ x y, a.c x = 0 → a.c y = 0 → W (x*y) = W x + W y + R.f x.2 y.2 • b.r
  square : ∀ x, a.c x = 0 → j x x = b.c (W x) (W x) + b.n x.2 * L (W x)

theorem shift_square (b : Pattern a) (v) (t : F) :
    b.c (v + t • b.r) (v + t • b.r) = b.c v v + t * b.c b.r b.r := by
  rcases scalar_cases t with rfl|rfl
  · rw [zero_smul,add_zero,zero_mul,add_zero]
  rw [one_smul,one_mul,b.normal.diagonal,b.radical v,tensor_add_self,add_zero]

theorem Root.origin (R : b.Root g L) (hl : L b.r = 1) : Nonempty (Origin R) := by
  obtain ⟨p,hp,hv,hm⟩ := a.clear_exists b.r L hl b.axis
  let clear : Vec e →ₗ[F] Vec e := LinearMap.id + L.smulRight b.r
  have hc (w) : L (clear w) = 0 := by
    change L (w + L w • b.r) = 0
    rw [map_add,map_smul,smul_eq_mul,hl,mul_one,tensor_add_self]
  let q := fun x => clear (p x)
  have hq : q 1 = 0 := by simp [q,hp]
  have hqv (v) : q (firstFactor a.S v) = v + L v • b.r := by
    have hz : L (p (firstFactor a.S v)) = 0 := by rw [hv]; exact hc v
    change p _ + L (p _) • b.r = _
    rw [hz,zero_smul,add_zero,hv]
  have hqa (x y) (hx : a.c x = 0) (hy : a.c y = 0) : q (x*y) = q x + q y := by
    dsimp only [q]; rw [hm _ _ hx hy,map_add]
  let j := fun x y => b.c (q x) (q y) + R.k x y
  let W := fun x => q x + R.u.u x • b.r
  have hw (v) : W (firstFactor a.S v) = v := by
    dsimp only [W]
    rw [hqv,R.u.middle,add_assoc,twice,add_zero]
  have hs (x) (hx : a.c x = 0) : j x x = b.c (W x) (W x) + b.n x.2 * L (W x) := by
    dsimp only [j,W]
    rw [R.diag x hx,shift_square,map_add,map_smul,smul_eq_mul,hl,mul_one,
      show L (q x) = 0 from hc _,zero_add]
    ring
  have hk : a.Law (fun x y => b.c (q x) (q y)) := by
    refine ⟨fun x _ => ?_,fun x _ => ?_,fun x y z hx hy hz => ?_⟩
    · dsimp only; rw [hq,b.normal.left]
    · dsimp only; rw [hq,b.normal.right]
    · dsimp only; rw [hqa _ _ hx hy,hqa _ _ hy hz,b.normal.assoc]
  refine ⟨⟨j,⟨hk.add R.law,fun v => ?_,fun x hx => ?_⟩,W,hw,fun x y hx hy => ?_,hs⟩⟩
  · rw [middleSquare,hs _ (a.kills (a.first _)),hw]
    change b.c v v + b.n 0 * L v = _
    rw [map_zero,zero_mul,add_zero]
  · simp only [mix,skewBit,j,hqv,hl,one_smul,twice,b.normal.left,b.normal.right,zero_add]
    exact R.mark x hx
  · dsimp only [W]
    rw [hqa _ _ hx hy,R.u.mul _ _ hx hy,add_smul,add_smul]
    abel

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
