module

public import Gruppen2048.PcBlockSize
public import Gruppen2048.ShortPairParents
public import Gruppen2048.ShortPairSum0
public import Gruppen2048.ShortPairSum1
public import Gruppen2048.ShortPairSum10
public import Gruppen2048.ShortPairSum2
public import Gruppen2048.ShortPairSum3
public import Gruppen2048.ShortPairSum4
public import Gruppen2048.ShortPairSum5
public import Gruppen2048.ShortPairSum6
public import Gruppen2048.ShortPairSum7
public import Gruppen2048.ShortPairSum8
public import Gruppen2048.ShortPairSum9

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ThreeTwoThree21

open Mark

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem groups11 : BlockSize [3,2,3,2] 1 final10 31717 := by
  have h :=
    BlockSize.append certifiedPart0 (
    BlockSize.append certifiedPart1 (
    BlockSize.append certifiedPart2 (
    BlockSize.append certifiedPart3 (
    BlockSize.append certifiedPart4 (
    BlockSize.append certifiedPart5 (
    BlockSize.append certifiedPart6 (
    BlockSize.append certifiedPart7 (
    BlockSize.append certifiedPart8 (
    BlockSize.append certifiedPart9 (
    BlockSize.append certifiedPart10 (
    BlockSize.append certifiedPart11 (
    BlockSize.append certifiedPart12 (
    BlockSize.append certifiedPart13 (
    BlockSize.append certifiedPart14 (
    BlockSize.append certifiedPart15 (
    BlockSize.append certifiedPart16 (
    BlockSize.append certifiedPart17 (
    BlockSize.append certifiedPart18 (
    BlockSize.append certifiedPart19 (
    BlockSize.append certifiedPart20 (
    BlockSize.append certifiedPart21 (
    BlockSize.append certifiedPart22 (
    BlockSize.append certifiedPart23 (
    BlockSize.append certifiedPart24 (
    BlockSize.append certifiedPart25 (
    BlockSize.append certifiedPart26 (
    BlockSize.append certifiedPart27 (
    BlockSize.append certifiedPart28 (
    BlockSize.append certifiedPart29 (
    BlockSize.append certifiedPart30 (
    BlockSize.append certifiedPart31 (
    BlockSize.append certifiedPart32 (
    BlockSize.append certifiedPart33 (
    BlockSize.append certifiedPart34 (
    BlockSize.append certifiedPart35 (
    BlockSize.append certifiedPart36 (
    BlockSize.append certifiedPart37 (
    BlockSize.append certifiedPart38 (
    BlockSize.append certifiedPart39 (
    BlockSize.append certifiedPart40 (
    BlockSize.append certifiedPart41 (
    BlockSize.append certifiedPart42 (
    BlockSize.append certifiedPart43 (
    BlockSize.append certifiedPart44 (
    BlockSize.append certifiedPart45 (
    BlockSize.append certifiedPart46 (
    BlockSize.append certifiedPart47 (
    BlockSize.append certifiedPart48 (
    BlockSize.append certifiedPart49 (
    BlockSize.append certifiedPart50 (
    certifiedPart51)))))))))))))))))))))))))))))))))))))))))))))))))))
  exact h

theorem exact_32321 : profileCount [3,2,3,2,1] = 31717 :=
  groups11.count_eq stage10 apart10 (by decide) (by decide)

end Gruppen2048.PC.ThreeTwoThree21

