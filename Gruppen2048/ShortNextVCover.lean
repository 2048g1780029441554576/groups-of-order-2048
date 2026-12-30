module

public import Gruppen2048.PcSquareApart
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextVGlue
public import Gruppen2048.ShortNextVPivots
public import Gruppen2048.ShortNextVVector0
public import Gruppen2048.ShortNextVVector1
public import Gruppen2048.ShortNextVVector2
public import Gruppen2048.ShortNextVVector35
public import Gruppen2048.ShortNextVVector36
public import Gruppen2048.ShortNextVVector616
public import Gruppen2048.ShortNextVVector656
public import Gruppen2048.ShortNextVVector72

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree Mark.Slope
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem coverage7 : FlagCoverAt [5] 2 shortElem5 bases7 :=
  assembleCover full0 full1 full2 full35 full36 full72 full616 full656

end Gruppen2048.PC.ShortNextV
