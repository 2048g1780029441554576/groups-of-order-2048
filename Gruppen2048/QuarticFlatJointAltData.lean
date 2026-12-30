module

public import Gruppen2048.QuarticFlatJointAltCount

/-! Complete lists of the alternating forms in ranks two and four. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def forms2 := [[0,0],[2,1]]

def forms4 := [[0,0,0,0],
  [2,1,0,0],
  [4,0,1,0],
  [6,1,1,0],
  [0,4,2,0],
  [2,5,2,0],
  [4,4,3,0],
  [6,5,3,0],
  [8,0,0,1],
  [10,1,0,1],
  [12,0,1,1],
  [14,1,1,1],
  [8,4,2,1],
  [10,5,2,1],
  [12,4,3,1],
  [14,5,3,1],
  [0,8,0,2],
  [2,9,0,2],
  [4,8,1,2],
  [6,9,1,2],
  [0,12,2,2],
  [2,13,2,2],
  [4,12,3,2],
  [6,13,3,2],
  [8,8,0,3],
  [10,9,0,3],
  [12,8,1,3],
  [14,9,1,3],
  [8,12,2,3],
  [10,13,2,3],
  [12,12,3,3],
  [14,13,3,3],
  [0,0,8,4],
  [2,1,8,4],
  [4,0,9,4],
  [6,1,9,4],
  [0,4,10,4],
  [2,5,10,4],
  [4,4,11,4],
  [6,5,11,4],
  [8,0,8,5],
  [10,1,8,5],
  [12,0,9,5],
  [14,1,9,5],
  [8,4,10,5],
  [10,5,10,5],
  [12,4,11,5],
  [14,5,11,5],
  [0,8,8,6],
  [2,9,8,6],
  [4,8,9,6],
  [6,9,9,6],
  [0,12,10,6],
  [2,13,10,6],
  [4,12,11,6],
  [6,13,11,6],
  [8,8,8,7],
  [10,9,8,7],
  [12,8,9,7],
  [14,9,9,7],
  [8,12,10,7],
  [10,13,10,7],
  [12,12,11,7],
  [14,13,11,7]]

theorem forms2_ok : AltList 2 forms2 := by
  constructor <;> decide +kernel

theorem forms4_ok : AltList 4 forms4 := by
  constructor <;> decide +kernel

theorem forms4_id : sympCount 4 [1,2,4,8] forms4 = 28 := by decide +kernel

#print axioms forms4_ok
#print axioms forms4_id

end Gruppen2048.Binary.Fourth.Flat.Joint
