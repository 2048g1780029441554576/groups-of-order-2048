module

public import Gruppen2048.LayerCorrected

/-! Die explizite Steigung der Restscherung. Die drei Summanden
sind f² a, f¹(−,a) und z g. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    (x : Lower r) (a : Vec d →ₗ[F] Vec e) (z : Vec h →ₗ[F] Vec k)

def slopeAt (v : Vec d) :=
  x.val.2.1 (a v) + x.val.2.2 v (a v) + z (diag x.val.1 v)

def slope := columns (slopeAt x a z)

noncomputable def changeTerm (u v : Twist A.s) :=
  bottom r x u v - bottom r x (midMove A.s a u) (midMove A.s a v) +
    z (bil x.val.1 u.2 v.2)

theorem slope_spec :
    diag (slope x a z) = slopeAt x a z ∧
    Exact (fun u v => changeTerm x a z u v - bil (slope x a z) u.2 v.2) := by
  obtain ⟨p,hp,he⟩ := mid_vary (phi_tri _ _ _) (bottom_input x) a
  let l := fun j => z (x.val.1 j)
  have hl (u v) : bil l u v = z (bil x.val.1 u v) := by
    simp only [bil,l,map_sum,map_smul]
  have hd : diag (p+l) = slopeAt x a z := by
    funext v
    rw [diag_add,hp,slopeAt]
    exact congrArg (_ + ·) (hl v v)
  have hh : slope x a z = p+l := by rw [slope,← hd,columns_diag]
  rw [hh]
  refine ⟨hd,?_⟩
  convert he using 1
  funext u v
  have ha (u v) : bil (p+l) u v = bil p u v + bil l u v := by
    simp only [bil,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  rw [changeTerm,ha,hl,add_sub_add_right_eq_sub]

theorem slope_zero : slope (0 : Lower r) a z = 0 := by
  apply diag_injective
  funext v
  rw [(slope_spec _ _ _).1,diag_zero]
  change (0 : Vec k) + 0 + z (diag (0 : Pair d → Vec h) v) = 0
  rw [diag_zero,map_zero,zero_add,zero_add]

theorem slope_add (y : Lower r) : slope (x+y) a z = slope x a z + slope y a z := by
  apply diag_injective
  funext v
  rw [(slope_spec _ _ _).1,diag_add,(slope_spec _ _ _).1,(slope_spec _ _ _).1]
  change (x.val.2.1+y.val.2.1) (a v) + (x.val.2.2+y.val.2.2) v (a v) +
    z (diag (x.val.1+y.val.1) v) = _
  simp only [slopeAt,LinearMap.add_apply,diag_add,map_add]
  abel

#print axioms slope_spec
#print axioms slope_add

end Gruppen2048.Binary.Fourth.Layer.Start
