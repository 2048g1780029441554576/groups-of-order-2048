module

public import Gruppen2048.Pc32321BaseInit
public import Gruppen2048.ShortPairGroup0
public import Gruppen2048.ShortPairGroup1
public import Gruppen2048.ShortPairGroup2
public import Gruppen2048.ShortPairGroup3

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ThreeTwoThree21

open Mark TwoTwoThree ThreeTwoThree

set_option maxHeartbeats 320000000
set_option maxRecDepth 8192

theorem pieces10 : PieceRun [3,2,3] 2 final8 final10 := by
  have h :=
    PieceRun.append set10_0 (
    PieceRun.append set10_1 (
    PieceRun.append set10_2 (
    set10_3)))
  exact h

private theorem total10 :
    Stage [3,2,3,2] (growsLayer 8 2) final10 ∧ final10.Pairwise Apart :=
  pieces10.total ThreeTwoThree.stage8 ThreeTwoThree.apart8

theorem stage10 : Stage [3,2,3,2] (growsLayer 8 2) final10 := total10.1

theorem apart10 : final10.Pairwise Apart := total10.2

end Gruppen2048.PC.ThreeTwoThree21

