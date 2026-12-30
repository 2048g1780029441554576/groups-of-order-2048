module

public import Gruppen2048.CubicWideBinding
public import Gruppen2048.CubicWideTotals722_0
public import Gruppen2048.CubicWideTotals722_4

/-! The two parents with seven solution planes each. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

theorem total0 : parentTotal s0 2 = 17924 :=
  (complete block0 reps5 table0 top0 model0 verified0).trans amount0

theorem total4 : parentTotal s4 2 = 211453 :=
  (complete block4 reps4 table4 top4 model4 verified4).trans amount4

#print axioms total0
#print axioms total4

end Gruppen2048.Binary.Third.Wide.Two
