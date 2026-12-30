module

public import Gruppen2048.ShortMiddleChunk0
public import Gruppen2048.ShortMiddleChunk1
public import Gruppen2048.ShortMiddleChunk10
public import Gruppen2048.ShortMiddleChunk11
public import Gruppen2048.ShortMiddleChunk12
public import Gruppen2048.ShortMiddleChunk13
public import Gruppen2048.ShortMiddleChunk14
public import Gruppen2048.ShortMiddleChunk15
public import Gruppen2048.ShortMiddleChunk16
public import Gruppen2048.ShortMiddleChunk17
public import Gruppen2048.ShortMiddleChunk18
public import Gruppen2048.ShortMiddleChunk19
public import Gruppen2048.ShortMiddleChunk2
public import Gruppen2048.ShortMiddleChunk3
public import Gruppen2048.ShortMiddleChunk4
public import Gruppen2048.ShortMiddleChunk5
public import Gruppen2048.ShortMiddleChunk6
public import Gruppen2048.ShortMiddleChunk7
public import Gruppen2048.ShortMiddleChunk8
public import Gruppen2048.ShortMiddleChunk9
public import Gruppen2048.ShortMiddleParents

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ThreeThreeTwoOne.LastTwo

open Mark TwoTwoThree

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem jointBlocks : BlockSize [3,3,2,1] 2 final9 52964 := by
  have h := (BlockSize.append (BlockSize.append (BlockSize.append (BlockSize.append chunk0 chunk1) (BlockSize.append chunk2 (BlockSize.append chunk3 chunk4))) (BlockSize.append (BlockSize.append chunk5 chunk6) (BlockSize.append chunk7 (BlockSize.append chunk8 chunk9)))) (BlockSize.append (BlockSize.append (BlockSize.append chunk10 chunk11) (BlockSize.append chunk12 (BlockSize.append chunk13 chunk14))) (BlockSize.append (BlockSize.append chunk15 chunk16) (BlockSize.append chunk17 (BlockSize.append chunk18 chunk19)))))
  exact h

theorem exact_Joint33212 : profileCount [3,3,2,1,2] = 52964 :=
  jointBlocks.count_eq stage9 apart9 (by decide) (by decide)

end Gruppen2048.PC.ThreeThreeTwoOne.LastTwo

