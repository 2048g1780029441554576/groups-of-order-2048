module

public import Gruppen2048.LayerPull

/-! Die Restgleichung nach dem Transport ist ein gewöhnlicher
zentraler Faktor auf H. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Above

open Third

variable {G G' H : Type} [Group G] [Group G'] [Group H] {d h k : ℕ}
    {D : Chart G H h} {E : Chart G' H h} {i : G ≃* G'} {j : H ≃* H} {w : H → Vec h}
    {T : Vec h →ₗ[F] Vec k} {ν : H → Vec d} {C : ActionData d h k}
    {t u : H → H → Third.Carrier T} (hi : Above D E i j w)
    (ht : D.Output ν T C 0 t) (hu : E.Output ν T C 0 u)
    (hj : ∀ x, ν (j x) = ν x) (hν : ∀ x y, ν (x*y) = ν x + ν y)
    {a : H → H → Vec k}
    (ha : ∀ x y, carrierInc T (a x y) = residue T ν C t u j w x y)

include hi ht hu hj hν in
theorem residue_diff (x y z : H) :
    diff (residue T ν C t u j w) x y z = 0 := by
  let v (x y : H) := carrierInc T (C (ν x) (w y))
  have hd : diff (residue T ν C t u j w) x y z =
      diff t x y z - diff u (j x) (j y) (j z) - diff v x y z := by
    simp only [diff,residue,mul_assoc,map_mul,v]
    abel
  rw [hd,ht.law,hu.law,hj]
  have hw := congrArg (C (ν x)) (hi.shift y z)
  simp only [map_add] at hw
  simp only [diff,v,hν,map_add C,LinearMap.add_apply,Pi.zero_apply,zero_add]
  simp only [← map_sub (carrierInc T),← map_add (carrierInc T)]
  rw [eq_sub_of_add_eq hw]
  refine Eq.trans (congrArg (carrierInc T) ?_) (map_zero _)
  abel

include hi ht hu hν ha in
theorem residue_normal : Normal a := by
  have hz : ν 1 = 0 := by simpa using hν 1 1
  have hl : liftW T w 1 = 0 := by rw [liftW,hi.zero]; rfl
  constructor
  · intro x
    apply carrierInc_injective T
    simp [ha,residue,hz,hl,ht.left,hu.left]
  · intro x
    apply carrierInc_injective T
    simp [ha,residue,hi.zero,hl,ht.right,hu.right]

include hi ht hu hj hν ha in
theorem residue_central : Central a := by
  have hn := hi.residue_normal ht hu hν ha
  refine ⟨hn.left,hn.right,fun x y z => ?_⟩
  have hh : diff a x y z = 0 := by
    apply carrierInc_injective T
    rw [diff,map_sub,map_sub,map_add,ha,ha,ha,ha,map_zero]
    exact hi.residue_diff ht hu hj hν x y z
  rw [diff,sub_eq_zero,sub_eq_iff_eq_add] at hh
  exact hh

#print axioms residue_central

end Gruppen2048.Binary.Fourth.Layer.Above
