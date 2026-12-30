module

public import Gruppen2048.ShortNextFParents
public import Gruppen2048.ShortNextFSize0
public import Gruppen2048.ShortNextFSize1164
public import Gruppen2048.ShortNextFSize1788
public import Gruppen2048.ShortNextFSize19
public import Gruppen2048.ShortNextFSize194
public import Gruppen2048.ShortNextFSize2
public import Gruppen2048.ShortNextFSize2286
public import Gruppen2048.ShortNextFSize2445
public import Gruppen2048.ShortNextFSize270
public import Gruppen2048.ShortNextFSize30
public import Gruppen2048.ShortNextFSize440
public import Gruppen2048.ShortNextFSize441
public import Gruppen2048.ShortNextFSize473
public import Gruppen2048.ShortNextFSize474
public import Gruppen2048.ShortNextFSize532
public import Gruppen2048.ShortNextFSize533
public import Gruppen2048.ShortNextFSize6
public import Gruppen2048.ShortNextFSize784
public import Gruppen2048.ShortNextFSize799
public import Gruppen2048.ShortNextFSize821
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextLayer

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ShortNextF
open Mark TwoTwoThree FourTwoTwo Mark.Slope Mark.Flag
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem sized : BlockSize [4,2,2,2] 1 final10 59073 := by
  have h := (BlockSize.append (BlockSize.append (BlockSize.append (BlockSize.append (BlockSize.append (BlockSize.append (BlockSize.append size10_0 size10_2) size10_6) (BlockSize.append size10_19 size10_30)) (BlockSize.append size10_194 size10_270)) (BlockSize.append (BlockSize.append size10_440 size10_441) (BlockSize.append (BlockSize.append size10_473 size10_474) (BlockSize.append size10_532 size10_533)))) (BlockSize.append (BlockSize.append (BlockSize.append size10_784 size10_799) size10_821) size10_1164)) (BlockSize.append (BlockSize.append size10_1788 size10_2286) size10_2445))
  exact h

theorem exact_42221 : profileCount [4,2,2,2,1] = 59073 :=
  sized.count_eq parents10.1 parents10.2 (by decide) (by decide)

end Gruppen2048.PC.ShortNextF
