module

public import Gruppen2048.Pc422BaseParents
public import Gruppen2048.ShortNextFSection0
public import Gruppen2048.ShortNextFSection1
public import Gruppen2048.ShortNextFSection10
public import Gruppen2048.ShortNextFSection11
public import Gruppen2048.ShortNextFSection12
public import Gruppen2048.ShortNextFSection13
public import Gruppen2048.ShortNextFSection14
public import Gruppen2048.ShortNextFSection15
public import Gruppen2048.ShortNextFSection16
public import Gruppen2048.ShortNextFSection17
public import Gruppen2048.ShortNextFSection18
public import Gruppen2048.ShortNextFSection19
public import Gruppen2048.ShortNextFSection2
public import Gruppen2048.ShortNextFSection20
public import Gruppen2048.ShortNextFSection21
public import Gruppen2048.ShortNextFSection22
public import Gruppen2048.ShortNextFSection23
public import Gruppen2048.ShortNextFSection24
public import Gruppen2048.ShortNextFSection25
public import Gruppen2048.ShortNextFSection26
public import Gruppen2048.ShortNextFSection27
public import Gruppen2048.ShortNextFSection28
public import Gruppen2048.ShortNextFSection29
public import Gruppen2048.ShortNextFSection3
public import Gruppen2048.ShortNextFSection30
public import Gruppen2048.ShortNextFSection31
public import Gruppen2048.ShortNextFSection32
public import Gruppen2048.ShortNextFSection33
public import Gruppen2048.ShortNextFSection34
public import Gruppen2048.ShortNextFSection35
public import Gruppen2048.ShortNextFSection36
public import Gruppen2048.ShortNextFSection37
public import Gruppen2048.ShortNextFSection38
public import Gruppen2048.ShortNextFSection39
public import Gruppen2048.ShortNextFSection4
public import Gruppen2048.ShortNextFSection40
public import Gruppen2048.ShortNextFSection41
public import Gruppen2048.ShortNextFSection42
public import Gruppen2048.ShortNextFSection43
public import Gruppen2048.ShortNextFSection44
public import Gruppen2048.ShortNextFSection45
public import Gruppen2048.ShortNextFSection46
public import Gruppen2048.ShortNextFSection47
public import Gruppen2048.ShortNextFSection5
public import Gruppen2048.ShortNextFSection6
public import Gruppen2048.ShortNextFSection7
public import Gruppen2048.ShortNextFSection8
public import Gruppen2048.ShortNextFSection9
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextLayer

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ShortNextF
open Mark TwoTwoThree FourTwoTwo Mark.Slope Mark.Flag
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

noncomputable def final10 : List Code := (((((((part10_0 ++ part10_2) ++ part10_6) ++ (part10_19 ++ part10_30)) ++ (part10_194 ++ part10_270)) ++ ((part10_440 ++ part10_441) ++ ((part10_473 ++ part10_474) ++ (part10_532 ++ part10_533)))) ++ (((part10_784 ++ part10_799) ++ part10_821) ++ part10_1164)) ++ ((part10_1788 ++ part10_2286) ++ part10_2445))

theorem pieces10 : PieceRun [4,2,2] 2 FourTwoTwo.final8 final10 := by
  have h := (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.endNext sect0 (PieceRun.endNext sect1 sect2)) (PieceRun.append sect3 (PieceRun.endNext sect4 sect5))) (PieceRun.endNext (PieceRun.append sect6 (PieceRun.append sect7 sect8)) (PieceRun.endNext sect9 (PieceRun.endNext sect10 sect11)))) (PieceRun.append (PieceRun.endNext (PieceRun.endNext sect12 (PieceRun.endNext sect13 sect14)) (PieceRun.endNext sect15 (PieceRun.endNext sect16 sect17))) (PieceRun.endNext (PieceRun.endNext sect18 (PieceRun.endNext sect19 sect20)) (PieceRun.endNext sect21 (PieceRun.endNext sect22 sect23))))) (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.endNext sect24 (PieceRun.endNext sect25 sect26)) (PieceRun.endNext sect27 (PieceRun.endNext sect28 sect29))) (PieceRun.append (PieceRun.endNext sect30 (PieceRun.endNext sect31 sect32)) (PieceRun.append sect33 (PieceRun.append sect34 sect35)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.append sect36 (PieceRun.append sect37 sect38)) (PieceRun.endNext sect39 (PieceRun.endNext sect40 sect41))) (PieceRun.endNext (PieceRun.endNext sect42 (PieceRun.endNext sect43 sect44)) (PieceRun.endNext sect45 (PieceRun.endNext sect46 sect47))))))
  exact h

theorem parents10 : Stage [4,2,2,2] (growsLayer 8 2) final10 ∧ final10.Pairwise Apart :=
  pieces10.total FourTwoTwo.stage8 FourTwoTwo.apart8

end Gruppen2048.PC.ShortNextF
