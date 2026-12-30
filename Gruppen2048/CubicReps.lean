module

public import Gruppen2048.CubicIntrinsicBurnside
public import Gruppen2048.ExactTwo

/-! Die fünf noch offenen Profile mit h = 1 werden auf bereits
geprüfte Listen von Konjugationsklassen zurückgeführt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic

theorem size4 : matrices4.length = 14 := by decide +kernel

theorem reduction461 :
    profileCount [4,6,1] =
      weighted 6 (representatives 4 matrices4 weights4) / 20160 := by
  have hh : frames 4 4 = 20160 := by decide +kernel
  rw [profile_weighted (by decide) (by decide) (by decide) reps4,hh]

theorem size5 : matrices5.length = 27 := by decide +kernel

theorem reduction551 :
    profileCount [5,5,1] =
      weighted 5 (representatives 5 matrices5 weights5) / 9999360 := by
  have hh : frames 5 5 = 9999360 := by decide +kernel
  rw [profile_weighted (by decide) (by decide) (by decide) reps5,hh]

theorem size6 : matrices6.length = 60 := by decide +kernel

theorem reduction641 :
    profileCount [6,4,1] =
      weighted 4 (representatives 6 matrices6 weights6) / 20158709760 := by
  have hh : frames 6 6 = 20158709760 := by decide +kernel
  rw [profile_weighted (by decide) (by decide) (by decide) reps6,hh]

theorem size7 : matrices7.length = 117 := by decide +kernel

theorem reduction731 :
    profileCount [7,3,1] =
      weighted 3 (representatives 7 matrices7 weights7) / 163849992929280 := by
  have hh : frames 7 7 = 163849992929280 := by decide +kernel
  rw [profile_weighted (by decide) (by decide) (by decide) reps7,hh]

theorem size8 : matrices8.length = 246 := by decide +kernel

theorem reduction821 :
    profileCount [8,2,1] =
      weighted 2 (representatives 8 matrices8 weights8) / 5348063769211699200 := by
  have hh : frames 8 8 = 5348063769211699200 := by decide +kernel
  rw [profile_weighted (by decide) (by decide) (by decide) reps8,hh]

end Gruppen2048.Binary.Third.Intrinsic
