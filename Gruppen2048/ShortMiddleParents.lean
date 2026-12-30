module

public import Gruppen2048.Pc3321FirstInit
public import Gruppen2048.ShortMiddleGroup0
public import Gruppen2048.ShortMiddleGroup1
public import Gruppen2048.ShortMiddleGroup10
public import Gruppen2048.ShortMiddleGroup11
public import Gruppen2048.ShortMiddleGroup12
public import Gruppen2048.ShortMiddleGroup13
public import Gruppen2048.ShortMiddleGroup14
public import Gruppen2048.ShortMiddleGroup15
public import Gruppen2048.ShortMiddleGroup16
public import Gruppen2048.ShortMiddleGroup17
public import Gruppen2048.ShortMiddleGroup18
public import Gruppen2048.ShortMiddleGroup19
public import Gruppen2048.ShortMiddleGroup2
public import Gruppen2048.ShortMiddleGroup20
public import Gruppen2048.ShortMiddleGroup21
public import Gruppen2048.ShortMiddleGroup22
public import Gruppen2048.ShortMiddleGroup23
public import Gruppen2048.ShortMiddleGroup24
public import Gruppen2048.ShortMiddleGroup25
public import Gruppen2048.ShortMiddleGroup26
public import Gruppen2048.ShortMiddleGroup27
public import Gruppen2048.ShortMiddleGroup28
public import Gruppen2048.ShortMiddleGroup29
public import Gruppen2048.ShortMiddleGroup3
public import Gruppen2048.ShortMiddleGroup30
public import Gruppen2048.ShortMiddleGroup31
public import Gruppen2048.ShortMiddleGroup32
public import Gruppen2048.ShortMiddleGroup33
public import Gruppen2048.ShortMiddleGroup34
public import Gruppen2048.ShortMiddleGroup35
public import Gruppen2048.ShortMiddleGroup36
public import Gruppen2048.ShortMiddleGroup37
public import Gruppen2048.ShortMiddleGroup38
public import Gruppen2048.ShortMiddleGroup39
public import Gruppen2048.ShortMiddleGroup4
public import Gruppen2048.ShortMiddleGroup5
public import Gruppen2048.ShortMiddleGroup6
public import Gruppen2048.ShortMiddleGroup7
public import Gruppen2048.ShortMiddleGroup8
public import Gruppen2048.ShortMiddleGroup9

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ThreeThreeTwoOne

open Mark TwoTwoThree ThreeThree ThreeThreeTwo

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem pieces9 : PieceRun [3,3,2] 1 final8 final9 := by
  have h :=
    PieceRun.append set9_0 (
    PieceRun.append set9_1 (
    PieceRun.append set9_2 (
    PieceRun.append set9_3 (
    PieceRun.append set9_4 (
    PieceRun.append set9_5 (
    PieceRun.append set9_6 (
    PieceRun.append set9_7 (
    PieceRun.append set9_8 (
    PieceRun.append set9_9 (
    PieceRun.append set9_10 (
    PieceRun.append set9_11 (
    PieceRun.append set9_12 (
    PieceRun.append set9_13 (
    PieceRun.append set9_14 (
    PieceRun.append set9_15 (
    PieceRun.append set9_16 (
    PieceRun.append set9_17 (
    PieceRun.append set9_18 (
    PieceRun.append set9_19 (
    PieceRun.append set9_20 (
    PieceRun.append set9_21 (
    PieceRun.append set9_22 (
    PieceRun.append set9_23 (
    PieceRun.append set9_24 (
    PieceRun.append set9_25 (
    PieceRun.append set9_26 (
    PieceRun.append set9_27 (
    PieceRun.append set9_28 (
    PieceRun.append set9_29 (
    PieceRun.append set9_30 (
    PieceRun.append set9_31 (
    PieceRun.append set9_32 (
    PieceRun.append set9_33 (
    PieceRun.append set9_34 (
    PieceRun.append set9_35 (
    PieceRun.append set9_36 (
    PieceRun.append set9_37 (
    PieceRun.append set9_38 (
    set9_39)))))))))))))))))))))))))))))))))))))))
  exact h

private theorem total9 :
    Stage [3,3,2,1] (growsLayer 8 1) final9 ∧ final9.Pairwise Apart :=
  pieces9.total ThreeThreeTwo.stage8 ThreeThreeTwo.apart8

theorem stage9 : Stage [3,3,2,1] (growsLayer 8 1) final9 := total9.1

theorem apart9 : final9.Pairwise Apart := total9.2

end Gruppen2048.PC.ThreeThreeTwoOne

