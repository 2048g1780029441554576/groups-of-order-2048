module

public import Gruppen2048.CubicMomentTotals6
public import Gruppen2048.CubicMomentTotals7
public import Gruppen2048.CubicMomentPart6_0
public import Gruppen2048.CubicMomentPart6_1
public import Gruppen2048.CubicMomentPart6_2
public import Gruppen2048.CubicMomentPart6_3
public import Gruppen2048.CubicMomentPart6_4
public import Gruppen2048.CubicMomentPart6_5
public import Gruppen2048.CubicMomentPart6_6
public import Gruppen2048.CubicMomentPart6_7
public import Gruppen2048.CubicMomentPart6_8
public import Gruppen2048.CubicMomentPart6_9

/-! Die Momente und die Paarmassen für d = 6 und d = 7. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false

theorem system6_0 : systemSum 6 21 2 3 table6_2 0 spaces6 = 9349699238135638208 := by
  simp only [spaces6,systemSum_append,part6_0_0,part6_0_1,part6_0_2,part6_0_3,part6_0_4,part6_0_5,part6_0_6,part6_0_7,part6_0_8,part6_0_9]

theorem system6_1 : systemSum 6 21 2 3 table6_2 1 spaces6 = 27119150807237056 := by
  simp only [spaces6,systemSum_append,part6_1_0,part6_1_1,part6_1_2,part6_1_3,part6_1_4,part6_1_5,part6_1_6,part6_1_7,part6_1_8,part6_1_9]

theorem system6_2 : systemSum 6 21 2 3 table6_2 17 spaces6 = 113668593942464 := by
  simp only [spaces6,systemSum_append,part6_2_0,part6_2_1,part6_2_2,part6_2_3,part6_2_4,part6_2_5,part6_2_6,part6_2_7,part6_2_8,part6_2_9]

theorem totalCalc_two (tt L : List (List ℕ)) : totalCalc 6 21 2 3 tt L =
    systemSum 6 21 2 3 tt 0 L + 21 * systemSum 6 21 2 3 tt 1 L + 42 * systemSum 6 21 2 3 tt 17 L := by
  have h : ((List.range 3).map fun r => (framesCalc 2 r / framesCalc r r * framesCalc 3 r,diagCode 3 r)) =
      [(1,0),(21,1),(42,17)] := by decide
  have hh (g : ℕ × ℕ → ℕ) := congrArg (fun l => (l.map g).sum) h
  have h2 := hh fun p => p.1 * systemSum 6 21 2 3 tt p.2 L
  simp only [List.map_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h2
  refine Eq.trans ?_ (h2.trans (by ring))
  rfl

theorem total6_3_2 : total 6 3 2 = 9923975486033199872 := by
  rw [total_value (h := 2) (e := 3) places_good6 (L := spaces6) spaces6_good (by decide +kernel),table6_2_eq]
  rw [totalCalc_two]
  rw [system6_0,system6_1,system6_2]

theorem moment6_0_0 : moment 6 0 0 = 1 := by
  have hh := moment_step 6 0 0
  rw [total6_0_0] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_1_0 : moment 6 1 0 = 2097151 := by
  have hh := moment_step 6 1 0
  rw [total6_1_0] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_0] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_2_0 : moment 6 2 0 = 733006703275 := by
  have hh := moment_step 6 2 0
  rw [total6_2_0] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_0,moment6_1_0] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_3_0 : moment 6 3 0 = 54900840777134275 := by
  have hh := moment_step 6 3 0
  rw [total6_3_0] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_0,moment6_1_0,moment6_2_0] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_0_1 : moment 6 0 1 = 1 := by
  have hh := moment_step 6 0 1
  rw [total6_0_1] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_1_1 : moment 6 1 1 = 2099167 := by
  have hh := moment_step 6 1 1
  rw [total6_1_1] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_1] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_2_1 : moment 6 2 1 = 735122671360 := by
  have hh := moment_step 6 2 1
  rw [total6_2_1] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_1,moment6_1_1] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_3_1 : moment 6 3 1 = 55271357359421440 := by
  have hh := moment_step 6 3 1
  rw [total6_3_1] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_1,moment6_1_1,moment6_2_1] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_0_2 : moment 6 0 2 = 1 := by
  have hh := moment_step 6 0 2
  rw [total6_0_2] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_1_2 : moment 6 1 2 = 2103199 := by
  have hh := moment_step 6 1 2
  rw [total6_1_2] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_2] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_2_2 : moment 6 2 2 = 739367653570 := by
  have hh := moment_step 6 2 2
  rw [total6_2_2] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_2,moment6_1_2] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment6_3_2 : moment 6 3 2 = 56019282684479200 := by
  have hh := moment_step 6 3 2
  rw [total6_3_2] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment6_0_2,moment6_1_2,moment6_2_2] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_0_0 : moment 7 0 0 = 1 := by
  have hh := moment_step 7 0 0
  rw [total7_0_0] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_1_0 : moment 7 1 0 = 268435455 := by
  have hh := moment_step 7 1 0
  rw [total7_1_0] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment7_0_0] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_2_0 : moment 7 2 0 = 12009598872103595 := by
  have hh := moment_step 7 2 0
  rw [total7_2_0] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment7_0_0,moment7_1_0] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_0_1 : moment 7 0 1 = 1 := by
  have hh := moment_step 7 0 1
  rw [total7_0_1] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_1_1 : moment 7 1 1 = 268443583 := by
  have hh := moment_step 7 1 1
  rw [total7_1_1] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment7_0_1] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_2_1 : moment 7 2 1 = 12010689826899456 := by
  have hh := moment_step 7 2 1
  rw [total7_2_1] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment7_0_1,moment7_1_1] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_0_2 : moment 7 0 2 = 1 := by
  have hh := moment_step 7 0 2
  rw [total7_0_2] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_1_2 : moment 7 1 2 = 268459839 := by
  have hh := moment_step 7 1 2
  rw [total7_1_2] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment7_0_2] at hh
  norm_num [framesCalc] at hh
  omega

theorem moment7_2_2 : moment 7 2 2 = 12012871941764834 := by
  have hh := moment_step 7 2 2
  rw [total7_2_2] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← framesCalc_eq,moment7_0_2,moment7_1_2] at hh
  norm_num [framesCalc] at hh
  omega

theorem mass6_2 : ∑ᶠ E : Middle 6 2, pairWeight (dimT E.val) = 13046040 := by
  exact Nat.add_right_cancel ((weight_sum 6 2).trans (by rw [moment6_2_0,moment6_2_1,moment6_2_2]))

theorem mass6_3 : ∑ᶠ E : Middle 6 3, pairWeight (dimT E.val) = 6892160483430 := by
  exact Nat.add_right_cancel ((weight_sum 6 3).trans (by rw [moment6_3_0,moment6_3_1,moment6_3_2]))

theorem mass7_2 : ∑ᶠ E : Middle 7 2, pairWeight (dimT E.val) = 205273656 := by
  exact Nat.add_right_cancel ((weight_sum 7 2).trans (by rw [moment7_2_0,moment7_2_1,moment7_2_2]))


end Gruppen2048.Binary.Third.Moment
