module

public import Gruppen2048.LayerRootRowSeed
public import Gruppen2048.LayerMotionRest

/-! The lifted W elements form a homomorphism once each unit acts by
translation on all elements. Mixed commutation then needs only units. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Presentation.Law

open Third Third.Pairing

variable {d e : ℕ} {s : Family d e} {M : Type} [AddCommGroup M]
    {b : Law s M} {l : Vec e → M}

theorem unitTests (hz : l 0 = 0)
    (ha : ∀ i w, l (unit i+w) = l (unit i) + l w + b.c (W s (unit i)) (W s w))
    (hm : ∀ i j, b.act (unit i) (l (unit j)) + b.c (X s i) (W s (unit j)) =
      b.c (W s (unit j)) (X s i))
    (hq : ∀ i, b.c (X s i) (X s i) = l (cross s (unit i) (unit i)))
    (hs : ∀ i j, i ≠ j →
      let w := cross s (unit i) (unit j) + cross s (unit j) (unit i)
      b.c (X s i) (X s j) = l w + b.c (X s j) (X s i) + b.c (W s w) (X s j * X s i)) :
    b.Tests l := by
  let f (z : Vec e) : b.Ext := ⟨l z,W s z⟩
  let g (i : Fin d) : b.Ext := ⟨0,X s i⟩
  have hf0 : f 0 = 1 := ext b hz rfl
  have hfa (x y) : f (x+y) = f x * f y := by
    refine fromVectorUnits (fun v => ∀ z, f (v+z) = f v * f z) ?_ ?_ ?_ x y
    · intro z
      rw [zero_add,hf0,one_mul]
    · intro v w hv hw z
      rw [add_assoc,hv,hw,hv,mul_assoc]
    · intro i z
      refine ext b ?_ ((middle s).add _ _)
      change l (unit i+z) = l (unit i) + l z + b.act 0 (l z) + b.c (W s (unit i)) (W s z)
      rw [b.zero,add_zero,ha]
  have hfg (i u) : g i * f u = f u * g i := by
    refine fromVectorUnits (fun v => g i * f v = f v * g i) ?_ ?_ ?_ u
    · rw [hf0,mul_one,one_mul]
    · intro v w hv hw
      rw [hfa,← mul_assoc,hv,mul_assoc,hw,← mul_assoc]
    · intro j
      refine ext b ?_ ((middle s).comm _ (X s i)).symm
      change 0 + l (unit j) + b.act (unit i) (l (unit j)) + b.c (X s i) (W s (unit j)) =
        l (unit j) + 0 + b.act 0 0 + b.c (W s (unit j)) (X s i)
      rw [zero_add,add_zero,map_zero,add_zero,add_assoc,hm]
  refine ⟨hz,?_,?_,hq,hs⟩
  · intro x y
    have hu := congrArg Ext.val (hfa x y)
    change l (x+y) = l x + l y + b.act 0 (l y) + b.c (W s x) (W s y) at hu
    rwa [b.zero,add_zero] at hu
  · intro i w
    have hu := congrArg Ext.val (hfg i w)
    change 0 + l w + b.act (unit i) (l w) + b.c (X s i) (W s w) =
        l w + 0 + b.act 0 0 + b.c (W s w) (X s i) at hu
    rw [zero_add,add_zero,map_zero,add_zero,add_assoc] at hu
    exact add_left_cancel hu

#print axioms unitTests
end Gruppen2048.Binary.Fourth.Layer.Presentation.Law
