module

public import Gruppen2048.LayerRootRowSwitchCloseAll
public import Gruppen2048.LayerRootRowSwitchCredit0
public import Gruppen2048.LayerRootRowSwitchCredit1
public import Gruppen2048.LayerRootRowSwitchCredit2
public import Gruppen2048.LayerRootRowSwitchCredit3
public import Gruppen2048.LayerRootRowSwitchCredit4
public import Gruppen2048.LayerRootRowSwitchCredit5
public import Gruppen2048.LayerRootRowSwitchCredit6
public import Gruppen2048.LayerRootRowSwitchCredit7
public import Gruppen2048.LayerRootRowSwitchCredit8
public import Gruppen2048.LayerRootRowSwitchCredit9
public import Gruppen2048.LayerRootRowSwitchCredit10
public import Gruppen2048.LayerRootRowSwitchCredit11
public import Gruppen2048.LayerRootRowSwitchCredit12
public import Gruppen2048.LayerRootRowSwitchCredit13
public import Gruppen2048.LayerRootRowSwitchCredit14

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem complete_of_sheets
    (s0 : E0.witness.Sheet B0.framesAt E0.credits)
    (s1 : E1.witness.Sheet B1.framesAt E1.credits)
    (s2 : E2.witness.Sheet B2.framesAt E2.credits)
    (s3 : E3.witness.Sheet B3.framesAt E3.credits)
    (s4 : E4.witness.Sheet B4.framesAt E4.credits)
    (s5 : E5.witness.Sheet B5.framesAt E5.credits)
    (s6 : E6.witness.Sheet B6.framesAt E6.credits)
    (s7 : E7.witness.Sheet B7.framesAt E7.credits)
    (s8 : E8.witness.Sheet B8.framesAt E8.credits)
    (s9 : E9.witness.Sheet B9.framesAt E9.credits)
    (s10 : E10.witness.Sheet B10.framesAt E10.credits)
    (s11 : E11.witness.Sheet B11.framesAt E11.credits)
    (s12 : E12.witness.Sheet B12.framesAt E12.credits)
    (s13 : E13.witness.Sheet B13.framesAt E13.credits)
    (s14 : E14.witness.Sheet B14.framesAt E14.credits) :
    profileCount [3,4,3,1] = 3405164 :=
  close_all
    (E0.pricesOfSheet s0)
    (E1.pricesOfSheet s1)
    (E2.pricesOfSheet s2)
    (E3.pricesOfSheet s3)
    (E4.pricesOfSheet s4)
    (E5.pricesOfSheet s5)
    (E6.pricesOfSheet s6)
    (E7.pricesOfSheet s7)
    (E8.pricesOfSheet s8)
    (E9.pricesOfSheet s9)
    (E10.pricesOfSheet s10)
    (E11.pricesOfSheet s11)
    (E12.pricesOfSheet s12)
    (E13.pricesOfSheet s13)
    (E14.pricesOfSheet s14)

#print axioms complete_of_sheets

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
