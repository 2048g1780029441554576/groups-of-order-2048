module

public import Gruppen2048.LayerRootRowUnitTest

/-! Only one orientation of each swap needs certification. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Presentation.Law

open Third Third.Pairing

variable {d e : ℕ} {s : Family d e} {M : Type} [AddCommGroup M]
    {b : Law s M} {l : Vec e → M}

theorem orderedTests (hz : l 0 = 0)
    (ha : ∀ i w, l (unit i+w) = l (unit i) + l w + b.c (W s (unit i)) (W s w))
    (hm : ∀ i j, b.act (unit i) (l (unit j)) + b.c (X s i) (W s (unit j)) =
      b.c (W s (unit j)) (X s i))
    (hq : ∀ i, b.c (X s i) (X s i) = l (cross s (unit i) (unit i)))
    (hs : ∀ i j, i < j →
      let w := cross s (unit i) (unit j) + cross s (unit j) (unit i)
      b.c (X s i) (X s j) = l w + b.c (X s j) (X s i) + b.c (W s w) (X s j * X s i)) :
    b.Tests l := by
  apply unitTests hz ha hm hq
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hs i j h
  let f (z : Vec e) : b.Ext := ⟨l z,W s z⟩
  let g (u : Fin d) : b.Ext := ⟨0,X s u⟩
  have hf0 : f 0 = 1 := ext b hz rfl
  have hfa (x y) : f (x+y) = f x * f y := by
    refine fromVectorUnits (fun v => ∀ z, f (v+z) = f v * f z) ?_ ?_ ?_ x y
    · intro z
      rw [zero_add,hf0,one_mul]
    · intro v w hv hw z
      rw [add_assoc,hv,hw,hv,mul_assoc]
    · intro u z
      refine ext b ?_ ((middle s).add _ _)
      change l (unit u+z) = l (unit u) + l z + b.act 0 (l z) + b.c (W s (unit u)) (W s z)
      rw [b.zero,add_zero,ha]
  let w := cross s (unit i) (unit j) + cross s (unit j) (unit i)
  have he : g j * g i = f w * (g i * g j) := by
    refine ext b ?_ (Prod.ext ?_ ?_)
    · change 0 + 0 + b.act (unit j) 0 + b.c (X s j) (X s i) =
        l w + (0 + 0 + b.act (unit i) 0 + b.c (X s i) (X s j)) + b.act 0 _ +
          b.c (W s w) (X s i * X s j)
      simp only [map_zero,b.zero,add_zero,zero_add]
      unfold w
      rw [add_comm (cross s (unit i) (unit j))]
      exact hs j i h
    · change (0 : Vec e) + 0 + cross s (unit j) (unit i) =
        w + (0 + 0 + cross s (unit i) (unit j)) + cross s 0 (unit i + unit j)
      have hh : cross s 0 (unit i + unit j) = 0 := by simp [cross]
      simp only [hh,add_zero,zero_add]
      unfold w
      rw [add_comm (cross s (unit i) (unit j)),add_assoc,twice,add_zero]
    · change unit j + unit i = 0 + (unit i + unit j)
      rw [zero_add,add_comm]
  have rev : g i * g j = f w * (g j * g i) := by
    rw [he,← mul_assoc,← hfa,twice,hf0,one_mul]
  have hh := congrArg Ext.val rev
  change 0 + 0 + b.act (unit i) 0 + b.c (X s i) (X s j) =
    l w + (0 + 0 + b.act (unit j) 0 + b.c (X s j) (X s i)) + b.act 0 _ +
      b.c (W s w) (X s j * X s i) at hh
  simp only [map_zero,b.zero,add_zero,zero_add] at hh
  exact hh

#print axioms orderedTests

end Gruppen2048.Binary.Fourth.Layer.Presentation.Law
