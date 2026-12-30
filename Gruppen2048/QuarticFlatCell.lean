module

public import Gruppen2048.QuarticFlatIncidence

/-! The first fixed-character row for the identity class in dimension six. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem identity6 :
    row 6 21 places6 [1,2,4,8,16,32] 1 = 22413546774528 := by decide +kernel

end Gruppen2048.Binary.Fourth.Flat.Incidence
