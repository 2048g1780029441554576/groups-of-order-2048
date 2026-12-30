module

public import Gruppen2048.Pc33BaseActs0
public import Gruppen2048.PcGreedyAppend
public import Gruppen2048.PcGreedyCover
public import Gruppen2048.PcGreedyGood

@[expose] public section

namespace Gruppen2048.PC.ThreeGreedy

open Mark TwoTwoThree

set_option maxHeartbeats 320000000
set_option maxRecDepth 8192


export ThreeThree (r3_0 gs3_0 opts3_0 viable3_0 ready3_0 mark3_0 moves3_0 sub3_0 good3_0 actions3_0 small3_0)

theorem closed : greedyClosed opts3_0 = true := by decide +kernel

def words0 : List (List ℕ) := [[]]
theorem complete0 : greedyBases opts3_0 0 = words0 := rfl

end Gruppen2048.PC.ThreeGreedy
