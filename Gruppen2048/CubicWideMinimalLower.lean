module

public import Gruppen2048.CubicWideMinimalVerified
public import Gruppen2048.CubicWideRootMass5
public import Gruppen2048.CubicWideMinimalData52
public import Gruppen2048.CubicWideMinimalData53

/-! Complete lists for the smaller supports of profile [5,4,2]. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Witness

set_option maxRecDepth 100000
set_option Elab.async false

theorem verified52 : Verified places_good5 2 listData52 := by
  apply verified places_good5 (by decide)
  · rw [tables5_eq]
    exact listData52_ok
  · exact distinct_of_ascending _ (by decide +kernel)
  · rw [roots52]
    decide +kernel

theorem verified53 : Verified places_good5 3 listData53 := by
  apply verified places_good5 (by decide)
  · rw [tables5_eq]
    exact listData53_ok
  · exact distinct_of_ascending _ (by decide +kernel)
  · rw [roots53]
    decide +kernel

theorem lengths : listData52.length = 8 ∧ listData53.length = 88 := by decide +kernel

theorem counts : (listData52.map Entry.count).sum = 20 ∧
    (listData53.map Entry.count).sum = 2371 := by decide +kernel

#print axioms verified52
#print axioms verified53
#print axioms counts

end Gruppen2048.Binary.Third.Wide.Minimal
