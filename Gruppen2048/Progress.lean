module

public import Gruppen2048.ExactTwo
public import Gruppen2048.PcExact9
public import Gruppen2048.Pc23Exact
public import Gruppen2048.Pc32Exact
public import Gruppen2048.Pc222Exact
public import Gruppen2048.Pc2234Exact
public import Gruppen2048.Pc22223Exact
public import Gruppen2048.Pc22322Exact
public import Gruppen2048.Pc22331Exact
public import Gruppen2048.Pc23411Exact
public import Gruppen2048.Pc362Exact
public import Gruppen2048.Pc7211Exact
public import Gruppen2048.Pc223121Exact
public import Gruppen2048.Pc2231111Exact
public import Gruppen2048.Pc23231Exact
public import Gruppen2048.Pc3611Exact
public import Gruppen2048.Pc335Exact
public import Gruppen2048.Pc23222Exact
public import Gruppen2048.Pc223211Exact
public import Gruppen2048.Pc23312Exact
public import Gruppen2048.Pc222221Exact
public import Gruppen2048.Pc2321111Exact
public import Gruppen2048.Pc353Exact
public import Gruppen2048.Pc2222111Exact
public import Gruppen2048.Pc3233Exact
public import Gruppen2048.Pc232121Exact
public import Gruppen2048.Pc344Exact
public import Gruppen2048.PcJoint32222Exact
public import Gruppen2048.Pc3323Exact
public import Gruppen2048.Pc233111Exact
public import Gruppen2048.PcJoint32312Exact
public import Gruppen2048.Pc232211Exact
public import Gruppen2048.Cubic821Exact
public import Gruppen2048.Pc235Exact
public import Gruppen2048.Pc2342Exact
public import Gruppen2048.Pc2333Exact
public import Gruppen2048.PcSixExact
public import Gruppen2048.PcSevenExact
public import Gruppen2048.Cubic461Exact
public import Gruppen2048.Cubic551Exact
public import Gruppen2048.Cubic641Exact
public import Gruppen2048.Cubic731Exact
public import Gruppen2048.Pc23321Exact
public import Gruppen2048.CubicWideExact722
public import Gruppen2048.CubicWideExact623
public import Gruppen2048.PcJoint434Exact
public import Gruppen2048.Short322211Exact
public import Gruppen2048.FlatFinish
public import Gruppen2048.Short322121Exact
public import Gruppen2048.Short35111Exact
public import Gruppen2048.Flat33Finish
public import Gruppen2048.Flat34Finish
public import Gruppen2048.CubicWideExact533
public import Gruppen2048.CubicSupportExact632
public import Gruppen2048.QuarticFlatFinal72
public import Gruppen2048.QuarticFlatFinal63
public import Gruppen2048.ShortFourPlaneExact
public import Gruppen2048.ShortLineExact
public import Gruppen2048.FlatSFinish
public import Gruppen2048.FlatLFinish
public import Gruppen2048.CubicWideExact542
public import Gruppen2048.CubicSmallFinish443
public import Gruppen2048.CubicSmallFinish452
public import Gruppen2048.LayerComplete5222
public import Gruppen2048.ShortPairExact
public import Gruppen2048.PcJoint3332Exact
public import Gruppen2048.PcJoint3422Exact
public import Gruppen2048.ShortMiddlePlaneExact
public import Gruppen2048.LayerSymbolComplete4232
public import Gruppen2048.LayerSymbolComplete5231
public import Gruppen2048.LayerSymbolComplete6221
public import Gruppen2048.QuarticFlatFinal54
public import Gruppen2048.QuarticFlatFinal45
public import Gruppen2048.ShortWideExact
public import Gruppen2048.ShortDeepExact
public import Gruppen2048.Short323111Exact
public import Gruppen2048.ChainKernEnd
public import Gruppen2048.Short3221111Exact
public import Gruppen2048.LayerRootRowComplete4322
public import Gruppen2048.Pc3341Exact
public import Gruppen2048.LayerPeakComplete4331
public import Gruppen2048.FlatWExact
public import Gruppen2048.ShortBBlockExact
public import Gruppen2048.ShortNextFExact
public import Gruppen2048.LayerThin5321Join
public import Gruppen2048.LayerRootRowComplete3521
public import Gruppen2048.ShortMark33221
public import Gruppen2048.Mark42ProfileFinal
public import Gruppen2048.ChainDuoEnd
public import Gruppen2048.Kern432Final
public import Gruppen2048.Kern521Final
public import Gruppen2048.LayerDirect3431SeriesComplete3431
public import Gruppen2048.LayerSwitchCount40
public import Gruppen2048.OtherPart
public import Gruppen2048.AffineScalar
public import Gruppen2048.ScalarOddLower
public import Gruppen2048.HistProof
public import Gruppen2048.Result
public import Gruppen2048.Ten
public import Gruppen2048.Conjugacy

/-!
Der verfeinerte Schlusssatz fordert nur noch die verbleibenden Fälle.
Die Beiträge der Klassen 1, 2, 8, 9, 10 und 11 sind vollständig bewiesen.
Die verbliebenen Profile der Klassen 3 bis 7 bleiben offen.
-/

@[expose] public section

namespace Gruppen2048

open Binary

theorem scalar_odd (n : ℕ) : Nat.card (ScalarTypes (2*n+1)) = 3*n+2 :=
  le_antisymm (scalar_upper_odd n) (scalar_lower_odd n)

theorem scalar_nine : Nat.card (ScalarTypes 9) = 14 := scalar_odd 4

theorem count_two_if_ranks (h : RanksCorrect) : classCount 2 = 1774274116992170 :=
  class_from_table (by decide) check2 (table_two_of_ranks scalar_nine h)

theorem matches_ten : Matches 10 rows10 := by
  apply (matches_iff_remaining check10 (by decide)).mpr
  have he : remaining 10 = [[2,1,1,1,1,1,1,1,1,1]] := by decide +kernel
  intro p hp
  rw [he, List.mem_singleton] at hp
  subst p
  exact profile_ten

def tableFor : ℕ → Table
  | 2 => rows2
  | 3 => rows3
  | 4 => rows4
  | 5 => rows5
  | 6 => rows6
  | 7 => rows7
  | 8 => rows8
  | 9 => rows9
  | 10 => rows10
  | _ => []

theorem cyclic3 : profileCount (cyclicShape 9 2) = 36 := by
  rw [cyclic_formula (d := 8) (h := 2) (by decide) (by decide), AffineScalar.affine_formula]

theorem cyclic4 : profileCount (cyclicShape 8 3) = 32 := by
  rw [cyclic_formula (d := 7) (h := 3) (by decide) (by decide), AffineScalar.affine_formula]

theorem cyclic5 : profileCount (cyclicShape 7 4) = 27 := by
  rw [cyclic_formula (d := 6) (h := 4) (by decide) (by decide), AffineScalar.affine_formula]

theorem cyclic6 : profileCount (cyclicShape 6 5) = 23 := by
  rw [cyclic_formula (d := 5) (h := 5) (by decide) (by decide), AffineScalar.affine_formula]

theorem cyclic7 : profileCount (cyclicShape 5 6) = 18 := by
  rw [cyclic_formula (d := 4) (h := 6) (by decide) (by decide), AffineScalar.affine_formula]

theorem cyclic8 : profileCount (cyclicShape 4 7) = 14 := by
  rw [cyclic_formula (d := 3) (h := 7) (by decide) (by decide), AffineScalar.affine_formula]

theorem cyclic9 : profileCount (cyclicShape 3 8) = 9 := by
  rw [cyclic_formula (d := 2) (h := 8) (by decide) (by decide), AffineScalar.affine_formula]

theorem cyclic10 : profileCount (cyclicShape 2 9) = 5 := by
  rw [cyclic_formula (d := 1) (h := 9) (by decide) (by decide), AffineScalar.affine_formula]


theorem matches_eight : Matches 8 rows8 := by
  apply (matches_iff_remaining check8 (by decide)).mpr
  have he : remaining 8 = [[2,2,2,1,1,1,1,1], [2,3,1,1,1,1,1,1],
      [3,2,1,1,1,1,1,1], [4,1,1,1,1,1,1,1]] := by decide +kernel
  intro p hp
  rw [he] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact PC.Eight222.exact_222
  · exact PC.Eight23.exact_23
  · exact PC.Eight32.exact_32
  · exact cyclic8

theorem count_eight : classCount 8 = 1098 :=
  class_from_table (by decide) check8 matches_eight

theorem matches_nine : Matches 9 rows9 := by
  apply (matches_iff_remaining check9 (by decide)).mpr
  have he : remaining 9 = [[2,2,1,1,1,1,1,1,1], [3,1,1,1,1,1,1,1,1]] := by decide +kernel
  intro p hp
  rw [he] at hp
  rcases List.mem_cons.mp hp with rfl | h
  · exact PC.Nine.exact_nine
  · obtain rfl := List.mem_singleton.mp h
    exact cyclic9

theorem count_nine : classCount 9 = 40 :=
  class_from_table (by decide) check9 matches_nine

def special (c : ℕ) := cyclicShape (12-c) (c-1)

theorem special_count {c : ℕ} (h : 3 ≤ c) (hu : c ≤ 10) :
    profileCount (special c) = predicted (special c) (tableFor c) := by
  have hc : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cyclic3
  · exact cyclic4
  · exact cyclic5
  · exact cyclic6
  · exact cyclic7
  · exact cyclic8
  · exact cyclic9
  · exact cyclic10

set_option synthInstance.maxSize 1024
/-- Profile, für die die Zählung noch fehlt. -/
def pendingProfiles (c : ℕ) : List Shape :=
  if c = 2 ∨ c = 8 ∨ c = 9 then [] else (remaining c).filter (fun p =>
    decide (¬ (3 ≤ c ∧ p = special c) ∧ ¬ (c = 4 ∧ p = [2,2,3,4]) ∧
      ¬ (c = 5 ∧ p = [2,2,2,2,3]) ∧ ¬ (c = 5 ∧ p = [2,2,3,2,2]) ∧
      ¬ (c = 5 ∧ p = [2,2,3,3,1]) ∧ ¬ (c = 5 ∧ p = [2,3,4,1,1]) ∧
      ¬ (c = 3 ∧ p = [3,6,2]) ∧
      ¬ (c = 7 ∧ p = [2,2,2,1,2,1,1]) ∧
      ¬ (c = 6 ∧ p = [2,2,3,1,2,1]) ∧
      ¬ (c = 7 ∧ p = [2,2,3,1,1,1,1]) ∧
      ¬ (c = 5 ∧ p = [2,3,2,3,1]) ∧
      ¬ (c = 4 ∧ p = [3,6,1,1]) ∧
      ¬ (c = 3 ∧ p = [3,3,5]) ∧
      ¬ (c = 5 ∧ p = [2,3,2,2,2]) ∧
      ¬ (c = 6 ∧ p = [2,2,3,2,1,1]) ∧
      ¬ (c = 5 ∧ p = [2,3,3,1,2]) ∧
      ¬ (c = 6 ∧ p = [2,2,2,2,2,1]) ∧
      ¬ (c = 7 ∧ p = [2,3,2,1,1,1,1]) ∧
      ¬ (c = 3 ∧ p = [3,5,3]) ∧
      ¬ (c = 7 ∧ p = [2,2,2,2,1,1,1]) ∧
      ¬ (c = 4 ∧ p = [3,2,3,3]) ∧
      ¬ (c = 6 ∧ p = [2,3,2,1,2,1]) ∧
      ¬ (c = 3 ∧ p = [3,4,4]) ∧
      ¬ (c = 5 ∧ p = [3,2,2,2,2]) ∧
      ¬ (c = 4 ∧ p = [3,3,2,3]) ∧
      ¬ (c = 6 ∧ p = [2,3,3,1,1,1]) ∧
      ¬ (c = 5 ∧ p = [3,2,3,1,2]) ∧
      ¬ (c = 6 ∧ p = [2,3,2,2,1,1]) ∧
      ¬ (c = 3 ∧ p = [8,2,1]) ∧
      ¬ (c = 4 ∧ p = [2,3,5,1]) ∧
      ¬ (c = 4 ∧ p = [2,3,4,2]) ∧
      ¬ (c = 4 ∧ p = [2,3,3,3]) ∧
      ¬ (c = 3 ∧ p = [4,6,1]) ∧
      ¬ (c = 3 ∧ p = [5,5,1]) ∧
      ¬ (c = 3 ∧ p = [6,4,1]) ∧
      ¬ (c = 3 ∧ p = [7,3,1]) ∧
      ¬ (c = 5 ∧ p = [2,3,3,2,1]) ∧
      ¬ (c = 3 ∧ p = [7,2,2]) ∧
      ¬ (c = 3 ∧ p = [6,2,3]) ∧
      ¬ (c = 3 ∧ p = [4,3,4]) ∧
      ¬ (c = 6 ∧ p = [3,2,2,2,1,1]) ∧
      ¬ (c = 7 ∧ p = [4,2,1,1,1,1,1]) ∧
      ¬ (c = 6 ∧ p = [3,2,2,1,2,1]) ∧
      ¬ (c = 5 ∧ p = [3,5,1,1,1]) ∧
      ¬ (c = 7 ∧ p = [3,3,1,1,1,1,1]) ∧
      ¬ (c = 6 ∧ p = [3,4,1,1,1,1]) ∧
      ¬ (c = 3 ∧ p = [5,3,3]) ∧
      ¬ (c = 3 ∧ p = [6,3,2]) ∧
      ¬ (c = 4 ∧ p = [7,2,1,1]) ∧
      ¬ (c = 4 ∧ p = [6,3,1,1]) ∧
      ¬ (c = 5 ∧ p = [4,2,2,1,2]) ∧
      ¬ (c = 6 ∧ p = [4,2,2,1,1,1]) ∧
      ¬ (c = 5 ∧ p = [6,2,1,1,1]) ∧
      ¬ (c = 6 ∧ p = [5,2,1,1,1,1]) ∧
      ¬ (c = 3 ∧ p = [5,4,2]) ∧
      ¬ (c = 3 ∧ p = [4,4,3]) ∧
      ¬ (c = 3 ∧ p = [4,5,2]) ∧
      ¬ (c = 4 ∧ p = [5,2,2,2]) ∧
      ¬ (c = 5 ∧ p = [3,2,3,2,1]) ∧
      ¬ (c = 4 ∧ p = [3,3,3,2]) ∧
      ¬ (c = 4 ∧ p = [3,4,2,2]) ∧
      ¬ (c = 5 ∧ p = [3,3,2,1,2]) ∧
      ¬ (c = 4 ∧ p = [4,2,3,2]) ∧
      ¬ (c = 4 ∧ p = [5,2,3,1]) ∧
      ¬ (c = 4 ∧ p = [6,2,2,1]) ∧
      ¬ (c = 4 ∧ p = [5,4,1,1]) ∧
      ¬ (c = 4 ∧ p = [4,5,1,1]) ∧
      ¬ (c = 5 ∧ p = [3,4,2,1,1]) ∧
      ¬ (c = 6 ∧ p = [3,3,2,1,1,1]) ∧
      ¬ (c = 6 ∧ p = [3,2,3,1,1,1]) ∧
      ¬ (c = 5 ∧ p = [5,3,1,1,1]) ∧
      ¬ (c = 7 ∧ p = [3,2,2,1,1,1,1]) ∧
      ¬ (c = 4 ∧ p = [4,3,2,2]) ∧
      ¬ (c = 4 ∧ p = [3,3,4,1]) ∧
      ¬ (c = 4 ∧ p = [4,3,3,1]) ∧
      ¬ (c = 6 ∧ p = [4,3,1,1,1,1]) ∧
      ¬ (c = 5 ∧ p = [3,3,3,1,1]) ∧
      ¬ (c = 5 ∧ p = [4,2,2,2,1]) ∧
      ¬ (c = 4 ∧ p = [5,3,2,1]) ∧
      ¬ (c = 4 ∧ p = [3,5,2,1]) ∧
      ¬ (c = 5 ∧ p = [3,3,2,2,1]) ∧
      ¬ (c = 5 ∧ p = [4,2,3,1,1]) ∧
      ¬ (c = 5 ∧ p = [4,4,1,1,1]) ∧
      ¬ (c = 5 ∧ p = [4,3,2,1,1]) ∧
      ¬ (c = 5 ∧ p = [5,2,2,1,1]) ∧
      ¬ (c = 4 ∧ p = [3,4,3,1]) ∧
      ¬ (c = 4 ∧ p = [4,4,2,1]) ∧
      ¬ (c = 6 ∧ p = [2,2,2,1,2,2]) ∧ ¬ (c = 7 ∧ p = [2,2,2,1,1,1,2])))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pending_counts :
    ([2,3,4,5,6,7,8,9,10].map (fun c => (pendingProfiles c).length)) =
      [0,0,0,0,0,0,0,0,0] := by decide +kernel

/-- Sämtliche von der Liste gestrichenen Fälle sind ohne fremde
Zählannahmen bewiesen. -/
theorem solved_profiles {c : ℕ} (hu : c ≤ 10)
    (p : Shape) (hp : p ∈ candidates c) (h : p ∉ pendingProfiles c) :
    profileCount p = predicted p (tableFor c) := by
  by_cases hc : c = 2
  · subst c
    exact (matches_iff_candidates check2).mp matches_two p hp
  by_cases hn : c = 9
  · subst c
    exact (matches_iff_candidates check9).mp matches_nine p hp
  by_cases h8 : c = 8
  · subst c
    exact (matches_iff_candidates check8).mp matches_eight p hp
  rw [pendingProfiles, ite_eq_right (not_or.mpr ⟨hc,not_or.mpr ⟨h8,hn⟩⟩)] at h
  by_cases he : 3 ≤ c ∧ p = special c
  · obtain ⟨hl,rfl⟩ := he
    exact special_count hl hu
  by_cases h4 : c = 4 ∧ p = [2,2,3,4]
  · obtain ⟨rfl,rfl⟩ := h4
    exact PC.Four2234.exact_2234
  by_cases h5 : c = 5 ∧ p = [2,2,2,2,3]
  · obtain ⟨rfl,rfl⟩ := h5
    exact PC.Five22223.exact_22223
  by_cases h52 : c = 5 ∧ p = [2,2,3,2,2]
  · obtain ⟨rfl,rfl⟩ := h52
    exact PC.TwoTwoThreeTwo.exact_22322
  by_cases h53 : c = 5 ∧ p = [2,2,3,3,1]
  · obtain ⟨rfl,rfl⟩ := h53
    exact PC.TwoTwoThreeThree.exact_22331
  by_cases h_23411 : c = 5 ∧ p = [2,3,4,1,1]
  · obtain ⟨rfl,rfl⟩ := h_23411
    exact PC.TwoThreeFourOne.exact_23411
  by_cases h_362 : c = 3 ∧ p = [3,6,2]
  · obtain ⟨rfl,rfl⟩ := h_362
    exact PC.ThreeSix.exact_362
  by_cases h_7211 : c = 7 ∧ p = [2,2,2,1,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_7211
    exact PC.Last7211.exact_7211
  by_cases h_223121 : c = 6 ∧ p = [2,2,3,1,2,1]
  · obtain ⟨rfl,rfl⟩ := h_223121
    exact PC.TwoTwoThree121.exact_223121
  by_cases h_2231111 : c = 7 ∧ p = [2,2,3,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_2231111
    exact PC.TwoTwoThree1111.exact_2231111
  by_cases h_23231 : c = 5 ∧ p = [2,3,2,3,1]
  · obtain ⟨rfl,rfl⟩ := h_23231
    exact PC.TwoThreeTwoThree.exact_23231
  by_cases h_3611 : c = 4 ∧ p = [3,6,1,1]
  · obtain ⟨rfl,rfl⟩ := h_3611
    exact PC.ThreeSix.exact_3611
  by_cases h_335 : c = 3 ∧ p = [3,3,5]
  · obtain ⟨rfl,rfl⟩ := h_335
    exact PC.ThreeThree.exact_335
  by_cases h_23222 : c = 5 ∧ p = [2,3,2,2,2]
  · obtain ⟨rfl,rfl⟩ := h_23222
    exact PC.TwoThreeTwoTwo.exact_23222
  by_cases h_223211 : c = 6 ∧ p = [2,2,3,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_223211
    exact PC.TwoTwoThree211.exact_223211
  by_cases h_23312 : c = 5 ∧ p = [2,3,3,1,2]
  · obtain ⟨rfl,rfl⟩ := h_23312
    exact PC.TwoThreeThree12.exact_23312
  by_cases h_222221 : c = 6 ∧ p = [2,2,2,2,2,1]
  · obtain ⟨rfl,rfl⟩ := h_222221
    exact PC.TwoTwoTwoTwo21.exact_222221
  by_cases h_2321111 : c = 7 ∧ p = [2,3,2,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_2321111
    exact PC.TwoThreeTwo1111.exact_2321111
  by_cases h_353 : c = 3 ∧ p = [3,5,3]
  · obtain ⟨rfl,rfl⟩ := h_353
    exact PC.ThreeFive.exact_353
  by_cases h_2222111 : c = 7 ∧ p = [2,2,2,2,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_2222111
    exact PC.TwoTwoTwoTwo111.exact_2222111
  by_cases h_3233 : c = 4 ∧ p = [3,2,3,3]
  · obtain ⟨rfl,rfl⟩ := h_3233
    exact PC.ThreeTwoThree.exact_3233
  by_cases h_232121 : c = 6 ∧ p = [2,3,2,1,2,1]
  · obtain ⟨rfl,rfl⟩ := h_232121
    exact PC.TwoThreeTwo121.exact_232121
  by_cases h_344 : c = 3 ∧ p = [3,4,4]
  · obtain ⟨rfl,rfl⟩ := h_344
    exact PC.ThreeFour.exact_344
  by_cases h_Joint32222 : c = 5 ∧ p = [3,2,2,2,2]
  · obtain ⟨rfl,rfl⟩ := h_Joint32222
    exact PC.ThreeTwo222.exact_Joint32222
  by_cases h_3323 : c = 4 ∧ p = [3,3,2,3]
  · obtain ⟨rfl,rfl⟩ := h_3323
    exact PC.ThreeThreeTwo.exact_3323
  by_cases h_233111 : c = 6 ∧ p = [2,3,3,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_233111
    exact PC.TwoThreeThree111.exact_233111
  by_cases h_Joint32312 : c = 5 ∧ p = [3,2,3,1,2]
  · obtain ⟨rfl,rfl⟩ := h_Joint32312
    exact PC.ThreeTwoThree12.exact_Joint32312
  by_cases h_232211 : c = 6 ∧ p = [2,3,2,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_232211
    exact PC.TwoThreeTwo211.exact_232211
  by_cases h_821 : c = 3 ∧ p = [8,2,1]
  · obtain ⟨rfl,rfl⟩ := h_821
    exact Binary.Third.exact821
  by_cases h_461n : c = 3 ∧ p = [4,6,1]
  · obtain ⟨rfl,rfl⟩ := h_461n
    exact Binary.Third.exact461
  by_cases h_551n : c = 3 ∧ p = [5,5,1]
  · obtain ⟨rfl,rfl⟩ := h_551n
    exact Binary.Third.exact551
  by_cases h_641n : c = 3 ∧ p = [6,4,1]
  · obtain ⟨rfl,rfl⟩ := h_641n
    exact Binary.Third.exact641
  by_cases h_731n : c = 3 ∧ p = [7,3,1]
  · obtain ⟨rfl,rfl⟩ := h_731n
    exact Binary.Third.exact731
  by_cases h_23321n : c = 5 ∧ p = [2,3,3,2,1]
  · obtain ⟨rfl,rfl⟩ := h_23321n
    exact PC.TwoThreeThree21.exact_23321
  by_cases h_722n : c = 3 ∧ p = [7,2,2]
  · obtain ⟨rfl,rfl⟩ := h_722n
    exact Binary.Third.Wide.exact722
  by_cases h_623n : c = 3 ∧ p = [6,2,3]
  · obtain ⟨rfl,rfl⟩ := h_623n
    exact Binary.Third.Wide.exact623
  by_cases h_434n : c = 3 ∧ p = [4,3,4]
  · obtain ⟨rfl,rfl⟩ := h_434n
    exact PC.FourThree.LastFour.exact_Joint434
  by_cases h_322211n : c = 6 ∧ p = [3,2,2,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_322211n
    exact PC.ThreeTwo211.exact_322211
  by_cases h_4211111n : c = 7 ∧ p = [4,2,1,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_4211111n
    exact Flat.exact_4211111
  by_cases h_322121n : c = 6 ∧ p = [3,2,2,1,2,1]
  · obtain ⟨rfl,rfl⟩ := h_322121n
    exact PC.ThreeTwo121.exact_322121
  by_cases h_35111n : c = 5 ∧ p = [3,5,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_35111n
    exact PC.ThreeFive.exact_35111
  by_cases h_3311111n : c = 7 ∧ p = [3,3,1,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_3311111n
    exact Flat.exact_3311111
  by_cases h_341111n : c = 6 ∧ p = [3,4,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_341111n
    exact Flat.exact_341111
  by_cases h_533n : c = 3 ∧ p = [5,3,3]
  · obtain ⟨rfl,rfl⟩ := h_533n
    exact Binary.Third.Wide.exact533
  by_cases h_632n : c = 3 ∧ p = [6,3,2]
  · obtain ⟨rfl,rfl⟩ := h_632n
    exact Binary.Third.Support.exact632
  by_cases h_7211n : c = 4 ∧ p = [7,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_7211n
    exact Binary.Fourth.Flat.count_profile_7211
  by_cases h_6311n : c = 4 ∧ p = [6,3,1,1]
  · obtain ⟨rfl,rfl⟩ := h_6311n
    exact Binary.Fourth.Flat.count_profile_6311
  by_cases h_42212n : c = 5 ∧ p = [4,2,2,1,2]
  · obtain ⟨rfl,rfl⟩ := h_42212n
    exact PC.FourTwoTwoOne.exact_Joint42212
  by_cases h_422111n : c = 6 ∧ p = [4,2,2,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_422111n
    exact PC.FourTwoTwoEleven.exact_422111
  by_cases h_62111n : c = 5 ∧ p = [6,2,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_62111n
    exact Flat.exact_62111
  by_cases h_521111n : c = 6 ∧ p = [5,2,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_521111n
    exact Flat.exact_521111
  by_cases h_542n : c = 3 ∧ p = [5,4,2]
  · obtain ⟨rfl,rfl⟩ := h_542n
    exact Binary.Third.Wide.exact542
  by_cases h_443n : c = 3 ∧ p = [4,4,3]
  · obtain ⟨rfl,rfl⟩ := h_443n
    exact Binary.Third.Small.Finish443.profile
  by_cases h_452n : c = 3 ∧ p = [4,5,2]
  · obtain ⟨rfl,rfl⟩ := h_452n
    exact Binary.Third.Small.Finish452.profile
  by_cases h_5222n : c = 4 ∧ p = [5,2,2,2]
  · obtain ⟨rfl,rfl⟩ := h_5222n
    exact Binary.Fourth.Layer.Pilot5222.complete5222
  by_cases h_32321n : c = 5 ∧ p = [3,2,3,2,1]
  · obtain ⟨rfl,rfl⟩ := h_32321n
    exact PC.ThreeTwoThree21.exact_32321
  by_cases h_3332n : c = 4 ∧ p = [3,3,3,2]
  · obtain ⟨rfl,rfl⟩ := h_3332n
    exact PC.ThreeThreeThree.LastTwo.exact_Joint3332
  by_cases h_3422n : c = 4 ∧ p = [3,4,2,2]
  · obtain ⟨rfl,rfl⟩ := h_3422n
    exact PC.ThreeFourTwo.LastTwo.exact_Joint3422
  by_cases h_33212n : c = 5 ∧ p = [3,3,2,1,2]
  · obtain ⟨rfl,rfl⟩ := h_33212n
    exact PC.ThreeThreeTwoOne.LastTwo.exact_Joint33212
  by_cases h_4232n : c = 4 ∧ p = [4,2,3,2]
  · obtain ⟨rfl,rfl⟩ := h_4232n
    exact Binary.Fourth.Layer.Root4232.complete4232
  by_cases h_5231n : c = 4 ∧ p = [5,2,3,1]
  · obtain ⟨rfl,rfl⟩ := h_5231n
    exact Binary.Fourth.Layer.Root5231.complete5231
  by_cases h_6221n : c = 4 ∧ p = [6,2,2,1]
  · obtain ⟨rfl,rfl⟩ := h_6221n
    exact Binary.Fourth.Layer.Root6221.complete6221
  by_cases h_5411n : c = 4 ∧ p = [5,4,1,1]
  · obtain ⟨rfl,rfl⟩ := h_5411n
    exact Binary.Fourth.Flat.count_profile_5411
  by_cases h_4511n : c = 4 ∧ p = [4,5,1,1]
  · obtain ⟨rfl,rfl⟩ := h_4511n
    exact Binary.Fourth.Flat.count_profile_4511
  by_cases h_34211n : c = 5 ∧ p = [3,4,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_34211n
    exact PC.ThreeFourTwoOne.exact_34211
  by_cases h_332111n : c = 6 ∧ p = [3,3,2,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_332111n
    exact PC.ThreeThreeTwoOneOne.LastOne.exact_332111
  by_cases h_323111n : c = 6 ∧ p = [3,2,3,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_323111n
    exact PC.ThreeTwoThree111.exact_323111
  by_cases h_53111n : c = 5 ∧ p = [5,3,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_53111n
    exact Chain.profile_53111
  by_cases h_3221111n : c = 7 ∧ p = [3,2,2,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_3221111n
    exact PC.ThreeTwo.exact_3221111
  by_cases h_4322n : c = 4 ∧ p = [4,3,2,2]
  · obtain ⟨rfl,rfl⟩ := h_4322n
    exact Binary.Fourth.Layer.Root4322.RawRows.complete4322
  by_cases h_3341n : c = 4 ∧ p = [3,3,4,1]
  · obtain ⟨rfl,rfl⟩ := h_3341n
    exact PC.ThreeThreeFour.LastOne.exact_3341
  by_cases h_4331n : c = 4 ∧ p = [4,3,3,1]
  · obtain ⟨rfl,rfl⟩ := h_4331n
    exact Binary.Fourth.Layer.Big.P4331.complete4331
  by_cases h_431111n : c = 6 ∧ p = [4,3,1,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_431111n
    exact Flat.V.Forest.exact_431111
  by_cases h_33311n : c = 5 ∧ p = [3,3,3,1,1]
  · obtain ⟨rfl,rfl⟩ := h_33311n
    exact PC.ShortB.Block.exact_33311
  by_cases h_42221n : c = 5 ∧ p = [4,2,2,2,1]
  · obtain ⟨rfl,rfl⟩ := h_42221n
    exact PC.ShortNextF.exact_42221
  by_cases h_5321n : c = 4 ∧ p = [5,3,2,1]
  · obtain ⟨rfl,rfl⟩ := h_5321n
    exact Binary.Fourth.Layer.Big.P5321.ThinRows.profile5321
  by_cases h_3521n : c = 4 ∧ p = [3,5,2,1]
  · obtain ⟨rfl,rfl⟩ := h_3521n
    exact Binary.Fourth.Layer.Root3521.RawRows.complete3521
  by_cases h_33221n : c = 5 ∧ p = [3,3,2,2,1]
  · obtain ⟨rfl,rfl⟩ := h_33221n
    exact PC.ShortMark.count33221
  by_cases h_42311n : c = 5 ∧ p = [4,2,3,1,1]
  · obtain ⟨rfl,rfl⟩ := h_42311n
    exact Fifth.Mark42.count42311
  by_cases h_44111n : c = 5 ∧ p = [4,4,1,1,1]
  · obtain ⟨rfl,rfl⟩ := h_44111n
    exact Chain.profile_44111
  by_cases h_43211n : c = 5 ∧ p = [4,3,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_43211n
    exact Fifth.Kern432.profile43211
  by_cases h_52211n : c = 5 ∧ p = [5,2,2,1,1]
  · obtain ⟨rfl,rfl⟩ := h_52211n
    exact Fifth.Sym5.exact_52211
  by_cases h_3431n : c = 4 ∧ p = [3,4,3,1]
  · obtain ⟨rfl,rfl⟩ := h_3431n
    exact Binary.Fourth.Layer.Root3431.Fold.Space.complete3431
  by_cases h_4421n : c = 4 ∧ p = [4,4,2,1]
  · obtain ⟨rfl,rfl⟩ := h_4421n
    exact Binary.Fourth.Layer.Big.P4421.Cash40.complete4421
  by_cases h45 : c = 4 ∧ p = [2,3,5,1]
  · obtain ⟨rfl,rfl⟩ := h45
    exact PC.TwoThreeFive.exact_2351
  by_cases h44 : c = 4 ∧ p = [2,3,4,2]
  · obtain ⟨rfl,rfl⟩ := h44
    exact PC.TwoThreeFour.exact_2342
  by_cases h43 : c = 4 ∧ p = [2,3,3,3]
  · obtain ⟨rfl,rfl⟩ := h43
    exact PC.TwoThreeThree.exact_2333
  by_cases h6 : c = 6 ∧ p = [2,2,2,1,2,2]
  · obtain ⟨rfl,rfl⟩ := h6
    exact PC.SixLast.exact_six_last
  by_cases h7 : c = 7 ∧ p = [2,2,2,1,1,1,2]
  · obtain ⟨rfl,rfl⟩ := h7
    exact PC.SevenLast.exact_seven_last
  have hf : possible p = false := by
    cases he' : possible p with
    | false => rfl
    | true => exact (h (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp,he'⟩,
        decide_eq_true ⟨he,h4,h5,h52,h53,h_23411,h_362,h_7211,h_223121,h_2231111,h_23231,h_3611,h_335,h_23222,h_223211,h_23312,h_222221,h_2321111,h_353,h_2222111,h_3233,h_232121,h_344,h_Joint32222,h_3323,h_233111,h_Joint32312,h_232211,h_821,h45,h44,h43,h_461n,h_551n,h_641n,h_731n,h_23321n,h_722n,h_623n,h_434n,h_322211n,h_4211111n,h_322121n,h_35111n,h_3311111n,h_341111n,h_533n,h_632n,h_7211n,h_6311n,h_42212n,h_422111n,h_62111n,h_521111n,h_542n,h_443n,h_452n,h_5222n,h_32321n,h_3332n,h_3422n,h_33212n,h_4232n,h_5231n,h_6221n,h_5411n,h_4511n,h_34211n,h_332111n,h_323111n,h_53111n,h_3221111n,h_4322n,h_3341n,h_4331n,h_431111n,h_33311n,h_42221n,h_5321n,h_3521n,h_33221n,h_42311n,h_44111n,h_43211n,h_52211n,h_3431n,h_4421n,h6,h7⟩⟩)).elim
  have good : ∀ i : Fin 11, ∀ r ∈ tableFor i.val, possible r.1 = true := by decide +kernel
  have ha : p ∉ (tableFor c).map Prod.fst := by
    intro hm
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hm
    rw [good ⟨c, by omega⟩ r hr'] at hf
    contradiction
  rw [excluded_zero p hf, predicted_absent ha]

/- Die restlichen Aufgaben betreffen ausschließlich positive Sollwerte. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem pending_positive : ∀ i : Fin 11, 2 ≤ i.val → ∀ p ∈ pendingProfiles i.val,
    0 < predicted p (tableFor i.val) := by
  decide +kernel

theorem solved_zeros {c : ℕ} (hl : 2 ≤ c) (hc : c ≤ 10) {p : Shape} (hp : p ∈ candidates c)
    (hz : predicted p (tableFor c) = 0) : profileCount p = 0 := by
  have hn : p ∉ pendingProfiles c := fun h =>
    (Nat.ne_of_gt (pending_positive ⟨c, by omega⟩ hl p h)) hz
  exact (solved_profiles hc p hp hn).trans hz

def Pending (c : ℕ) : Prop :=
  ∀ p ∈ pendingProfiles c, profileCount p = predicted p (tableFor c)

theorem from_pending {c n : ℕ} (hc : c ≤ 10) (hv : Valid c (tableFor c) n)
    (h : Pending c) : Matches c (tableFor c) := by
  apply (matches_iff_candidates hv).mpr
  intro p hp
  by_cases he : p ∈ pendingProfiles c
  · exact h p he
  exact solved_profiles hc p hp he

theorem total_if_remaining
    (h3 : Pending 3) (h4 : Pending 4) (h5 : Pending 5) (h6 : Pending 6)
    (h7 : Pending 7) :
    numberOfGroups 2048 = 1780029441554576 := by
  exact total_if_tables_correct matches_two
    (from_pending (c := 3) (by decide) check3 h3)
    (from_pending (c := 4) (by decide) check4 h4)
    (from_pending (c := 5) (by decide) check5 h5)
    (from_pending (c := 6) (by decide) check6 h6)
    (from_pending (c := 7) (by decide) check7 h7)
    matches_eight
    matches_nine
    matches_ten

theorem solved_count :
    ([2,3,4,5,6,7,8,9,10].map (fun c => (candidates c).length)).sum -
      ([2,3,4,5,6,7,8,9,10].map (fun c => (pendingProfiles c).length)).sum = 511 := by
  rw [candidate_counts, pending_counts]
  decide

end Gruppen2048
