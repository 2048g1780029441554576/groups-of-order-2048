module

public import Gruppen2048.ChainDuoOrb0
public import Gruppen2048.ChainDuoOrb1
public import Gruppen2048.ChainDuoOrb2
public import Gruppen2048.ChainDuoPack0p0
public import Gruppen2048.ChainDuoPack0p1
public import Gruppen2048.ChainDuoPack0p2
public import Gruppen2048.ChainDuoPack0p3
public import Gruppen2048.ChainDuoPack0p4
public import Gruppen2048.ChainDuoPack0p5
public import Gruppen2048.ChainDuoPack0p6
public import Gruppen2048.ChainDuoPack0p7
public import Gruppen2048.ChainDuoPack1p0
public import Gruppen2048.ChainDuoPack1p1
public import Gruppen2048.ChainDuoPack1p2
public import Gruppen2048.ChainDuoPack1p3
public import Gruppen2048.ChainDuoPack1p4
public import Gruppen2048.ChainDuoPack1p5
public import Gruppen2048.ChainDuoPack1p6
public import Gruppen2048.ChainDuoPack1p7
public import Gruppen2048.ChainDuoPack1p8
public import Gruppen2048.ChainDuoPack1p9
public import Gruppen2048.ChainDuoPack1p10
public import Gruppen2048.ChainDuoPack2p0
public import Gruppen2048.ChainDuoPack2p1
public import Gruppen2048.ChainDuoPack2p2
public import Gruppen2048.ChainDuoPack2p3
public import Gruppen2048.ChainDuoPack2p4
public import Gruppen2048.ChainDuoPack2p5
public import Gruppen2048.ChainDuoPack2p6
public import Gruppen2048.ChainDuoPack2p7
public import Gruppen2048.ChainDuoPack2p8
public import Gruppen2048.ChainDuoPack2p9
public import Gruppen2048.ChainDuoPack2p10
public import Gruppen2048.ChainDuoPack2p11
public import Gruppen2048.ChainDuoPack2p12
public import Gruppen2048.ChainDuoPack2p13
public import Gruppen2048.ChainDuoPack2p14
public import Gruppen2048.ChainDuoPack2p15
public import Gruppen2048.ChainDuoPack2p16
public import Gruppen2048.ChainDuoPack2p17
public import Gruppen2048.ChainDuoPack2p18
public import Gruppen2048.ChainDuoPack2p19
public import Gruppen2048.ChainDuoPack2p20
public import Gruppen2048.ChainDuoPack2p21
public import Gruppen2048.ChainDuoPack2p22
public import Gruppen2048.ChainDuoPack2p23
public import Gruppen2048.ChainDuoPack2p24
public import Gruppen2048.ChainDuoPack2p25
public import Gruppen2048.ChainDuoPack2p26
public import Gruppen2048.ChainDuoPack2p27
public import Gruppen2048.ChainDuoPack2p28
public import Gruppen2048.ChainDuoPack2p29
public import Gruppen2048.ChainDuoPack2p30
public import Gruppen2048.ChainDuoPack2p31
public import Gruppen2048.ChainDuoPack2p32
public import Gruppen2048.ChainDuoPack2p33
public import Gruppen2048.ChainDuoPack2p34
public import Gruppen2048.ChainDuoPack2p35
public import Gruppen2048.ChainDuoPack2p36

/-! Klassen skalarer Kozykel für [4,4,1,1,1]. Erzeugt von ketten/kern/summe44.py. -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Flat

set_option maxRecDepth 100000
set_option Elab.async false

theorem all0 : Rooms 0 forms0 := (.append cells0_0 (.append cells0_1 (.append cells0_2 (.append cells0_3 (.append cells0_4 (.append cells0_5 (.append cells0_6 cells0_7)))))))

theorem all1 : Rooms 1 forms1 := (.append cells1_0 (.append cells1_1 (.append cells1_2 (.append cells1_3 (.append cells1_4 (.append cells1_5 (.append cells1_6 (.append cells1_7 (.append cells1_8 (.append cells1_9 cells1_10))))))))))

theorem all2 : Rooms 2 forms2 := (.append cells2_0 (.append cells2_1 (.append cells2_2 (.append cells2_3 (.append cells2_4 (.append cells2_5 (.append cells2_6 (.append cells2_7 (.append cells2_8 (.append cells2_9 (.append cells2_10 (.append cells2_11 (.append cells2_12 (.append cells2_13 (.append cells2_14 (.append cells2_15 (.append cells2_16 (.append cells2_17 (.append cells2_18 (.append cells2_19 (.append cells2_20 (.append cells2_21 (.append cells2_22 (.append cells2_23 (.append cells2_24 (.append cells2_25 (.append cells2_26 (.append cells2_27 (.append cells2_28 (.append cells2_29 (.append cells2_30 (.append cells2_31 (.append cells2_32 (.append cells2_33 (.append cells2_34 (.append cells2_35 cells2_36))))))))))))))))))))))))))))))))))))

def outs (y : Typ) : List (ℕ × ℕ) := if y = 0 then out0 else if y = 1 then out1 else out2
def forms (y : Typ) : List (ℕ × ℕ) := if y = 0 then forms0 else if y = 1 then forms1 else forms2

theorem labels44 : Nat.card (Labels 4 4 1) = 250733 := by
  rw [card_rooms outs forms (fun y => ?_) (fun y => ?_) fun y => ?_]
  · decide +kernel
  · match y with
    | 0 => exact outs0
    | 1 => exact outs1
    | 2 => exact outs2
  · match y with
    | 0 => exact all0
    | 1 => exact all1
    | 2 => exact all2
  · match y with
    | 0 => exact ⟨_,_,orbs0⟩
    | 1 => exact ⟨_,_,orbs1⟩
    | 2 => exact ⟨_,_,orbs2⟩

end Gruppen2048.Chain.Two.Duo
