module

public import Gruppen2048.Pc4221BaseGroup20
public import Gruppen2048.Pc4221BaseGroup21
public import Gruppen2048.Pc4221BaseGroup22
public import Gruppen2048.Pc4221BaseGroup23
public import Gruppen2048.Pc4221BaseGroup24
public import Gruppen2048.Pc4221BaseGroup25
public import Gruppen2048.Pc4221BaseGroup26
public import Gruppen2048.Pc4221BaseGroup36
public import Gruppen2048.Pc4221BaseGroup37
public import Gruppen2048.Pc4221BaseGroup39
public import Gruppen2048.Pc4221BaseGroup40
public import Gruppen2048.Pc4221BaseGroup41
public import Gruppen2048.Pc4221BaseGroup42
public import Gruppen2048.Pc4221BaseGroup43
public import Gruppen2048.Pc4221BaseGroup44
public import Gruppen2048.Pc4221BaseGroup45
public import Gruppen2048.Pc4221BaseGroup46
public import Gruppen2048.Pc4221BaseGroup47
public import Gruppen2048.Pc4221BaseInit
public import Gruppen2048.Pc422BaseParents
public import Gruppen2048.ShortFourGroup0
public import Gruppen2048.ShortFourGroup1
public import Gruppen2048.ShortFourGroup10
public import Gruppen2048.ShortFourGroup11
public import Gruppen2048.ShortFourGroup12
public import Gruppen2048.ShortFourGroup13
public import Gruppen2048.ShortFourGroup14
public import Gruppen2048.ShortFourGroup15
public import Gruppen2048.ShortFourGroup16
public import Gruppen2048.ShortFourGroup17
public import Gruppen2048.ShortFourGroup18
public import Gruppen2048.ShortFourGroup19
public import Gruppen2048.ShortFourGroup2
public import Gruppen2048.ShortFourGroup27
public import Gruppen2048.ShortFourGroup28
public import Gruppen2048.ShortFourGroup29
public import Gruppen2048.ShortFourGroup3
public import Gruppen2048.ShortFourGroup30
public import Gruppen2048.ShortFourGroup31
public import Gruppen2048.ShortFourGroup32
public import Gruppen2048.ShortFourGroup33
public import Gruppen2048.ShortFourGroup34
public import Gruppen2048.ShortFourGroup35
public import Gruppen2048.ShortFourGroup38
public import Gruppen2048.ShortFourGroup4
public import Gruppen2048.ShortFourGroup5
public import Gruppen2048.ShortFourGroup6
public import Gruppen2048.ShortFourGroup7
public import Gruppen2048.ShortFourGroup8
public import Gruppen2048.ShortFourGroup9

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.FourTwoTwoOne

open Mark TwoTwoThree FourTwo FourTwoTwo

set_option maxHeartbeats 320000000
set_option maxRecDepth 32768

theorem pieces9 : PieceRun [4,2,2] 1 final8 final9 := by
  have h := (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.append group9_0 (PieceRun.append group9_1 group9_2)) (PieceRun.append group9_3 (PieceRun.append group9_4 group9_5))) (PieceRun.append (PieceRun.append group9_6 (PieceRun.append group9_7 group9_8)) (PieceRun.append group9_9 (PieceRun.append group9_10 group9_11)))) (PieceRun.append (PieceRun.append (PieceRun.append group9_12 (PieceRun.append group9_13 group9_14)) (PieceRun.append group9_15 (PieceRun.append group9_16 group9_17))) (PieceRun.append (PieceRun.append group9_18 (PieceRun.append group9_19 group9_20)) (PieceRun.append group9_21 (PieceRun.append group9_22 group9_23))))) (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.append group9_24 (PieceRun.append group9_25 group9_26)) (PieceRun.append group9_27 (PieceRun.append group9_28 group9_29))) (PieceRun.append (PieceRun.append group9_30 (PieceRun.append group9_31 group9_32)) (PieceRun.append group9_33 (PieceRun.append group9_34 group9_35)))) (PieceRun.append (PieceRun.append (PieceRun.append group9_36 (PieceRun.append group9_37 group9_38)) (PieceRun.append group9_39 (PieceRun.append group9_40 group9_41))) (PieceRun.append (PieceRun.append group9_42 (PieceRun.append group9_43 group9_44)) (PieceRun.append group9_45 (PieceRun.append group9_46 group9_47))))))
  exact h

private theorem total9 : Stage [4,2,2,1] (growsLayer 8 1) final9 ∧ final9.Pairwise Apart :=
  pieces9.total FourTwoTwo.stage8 FourTwoTwo.apart8

theorem stage9 : Stage [4,2,2,1] (growsLayer 8 1) final9 := total9.1

theorem apart9 : final9.Pairwise Apart := total9.2

end Gruppen2048.PC.FourTwoTwoOne

