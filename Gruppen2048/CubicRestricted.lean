module

public import Gruppen2048.CubicRestriction
public import Gruppen2048.CubicRank

/-! Zwei Punkte der Faser werden anhand der Quadrate auf dem affinen
Raum und der Kommutatoren auf dem Kern verglichen. Dies erfasst auch
den Fall eines leeren affinen Raums. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

namespace Datum

variable (A : Datum d e 1)

def residual (a b : Pair d → Vec 1) (U : Vec e →ₗ[F] Vec 1) : Pair d → Vec 1 :=
  a + motionMap A.s A.S A.B (U,0) - b

theorem residual_diag (a b : Pair d → Vec 1) (U : Vec e →ₗ[F] Vec 1) (x : Vec d) :
    diag (A.residual a b U) x = diag a x + U (quad A.s x) - diag b x := by
  rw [residual,diag_sub,diag_add,diag_motionMap]
  simp only [motion,LinearMap.zero_apply,map_zero,add_zero]

theorem residual_polar (a b : Pair d → Vec 1) (U : Vec e →ₗ[F] Vec 1) (x y : Vec d) :
    bil (A.residual a b U) x y + bil (A.residual a b U) y x =
      (bil a x y + bil a y x) + U (cross A.s x y + cross A.s y x) -
        (bil b x y + bil b y x) := by
  rw [← pol_diag,← pol_diag a,← pol_diag b]
  simp only [pol,residual_diag,motion_quad_add,map_add]
  abel

theorem restricted_eq (a b : Pair d → Vec 1) :
    A.point a = A.point b ↔
      ∃ U : Vec e →ₗ[F] Vec 1,
        (∀ x, A.B x = A.S → diag a x + U (quad A.s x) = diag b x) ∧
        (∀ x y, A.B x = 0 → A.B y = 0 →
          (bil a x y + bil a y x) + U (cross A.s x y + cross A.s y x) =
            bil b x y + bil b y x) := by
  unfold point
  rw [Submodule.Quotient.eq,motion_mem]
  refine exists_congr fun U => ?_
  have h := restriction_iff A.B A.S (A.residual a b U)
  simp only [residual_diag,residual_polar,sub_eq_iff_eq_add,zero_add] at h
  simpa only [add_comm (A.B _ _)] using h

end Datum

end Gruppen2048.Binary.Third
