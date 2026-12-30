module

public import Gruppen2048.QuarticFlatUniversal
public import Gruppen2048.QuarticFlatBridge

/-! Combine each scalar orbit count with the cyclic count for the two terminal ones. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

theorem classes_7211 : Nat.card (Code.Classes 7 2) = 200 :=
  (Code.target (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans target_7211

theorem profile_sum (d k : ℕ) (hd : 0 < d) (hs : d+k+3 = 11) :
    profileCount [d,k+1,1,1] = Nat.card (Chain.FallTypes 0 d k) + Nat.card (Code.Classes d (k+1)) := by
  refine (Chain.profile_fall d k 0 hs).trans ?_
  exact congrArg (Nat.card (Chain.FallTypes 0 d k) + ·) (Code.target (by omega) hd (by omega))

theorem profile_6311 (flat : Nat.card (Code.Classes 6 3) = 248484)
    (cyclic : Nat.card (Chain.FallTypes 0 6 2) = 308402729) :
    profileCount [6,3,1,1] = 308651213 := by
  rw [profile_sum 6 2 (by decide +kernel) (by decide +kernel),flat,cyclic]

theorem profile_5411 (flat : Nat.card (Code.Classes 5 4) = 8189749)
    (cyclic : Nat.card (Chain.FallTypes 0 5 3) = 344336825) :
    profileCount [5,4,1,1] = 352526574 := by
  rw [profile_sum 5 3 (by decide +kernel) (by decide +kernel),flat,cyclic]

theorem profile_4511 (flat : Nat.card (Code.Classes 4 5) = 570616)
    (cyclic : Nat.card (Chain.FallTypes 0 4 4) = 4095901) :
    profileCount [4,5,1,1] = 4666517 := by
  rw [profile_sum 4 4 (by decide +kernel) (by decide +kernel),flat,cyclic]

end Gruppen2048.Binary.Fourth.Flat
