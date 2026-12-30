module

public import Gruppen2048.PcShapeQuadratic
public import Gruppen2048.PcBinary41
public import Gruppen2048.PcBinary42
public import Gruppen2048.PcBinary43
public import Gruppen2048.PcBinary44
public import Gruppen2048.PcBinary45
public import Gruppen2048.PcBinary51
public import Gruppen2048.PcBinary52
public import Gruppen2048.PcBinary53
public import Gruppen2048.PcBinary54
public import Gruppen2048.PcBinary61
public import Gruppen2048.PcBinary62
public import Gruppen2048.PcBinary63
public import Gruppen2048.PcBinary71
public import Gruppen2048.PcBinary72
public import Gruppen2048.PcBinary81

@[expose] public section

namespace Gruppen2048.PC

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

open Binary

theorem count_shape42 : Nat.card (ShapedTypes 64 [4,2]) = 54 := by
  have h := Binary.count_defect 4 1
  rw [Binary.orbits42, Binary.orbits41] at h
  change Nat.card (ShapedTypes (2^(4+2)) [4,2]) = 54
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 4 2) + 7 = 54 + 7 from h.symm)

theorem count_shape43 : Nat.card (ShapedTypes 128 [4,3]) = 604 := by
  have h := Binary.count_defect 4 2
  rw [Binary.orbits43, Binary.orbits42] at h
  change Nat.card (ShapedTypes (2^(4+3)) [4,3]) = 604
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 4 3) + 61 = 604 + 61 from h.symm)

theorem count_shape44 : Nat.card (ShapedTypes 256 [4,4]) = 3566 := by
  have h := Binary.count_defect 4 3
  rw [Binary.orbits44, Binary.orbits43] at h
  change Nat.card (ShapedTypes (2^(4+4)) [4,4]) = 3566
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 4 4) + 665 = 3566 + 665 from h.symm)

theorem count_shape45 : Nat.card (ShapedTypes 512 [4,5]) = 6709 := by
  have h := Binary.count_defect 4 4
  rw [Binary.orbits45, Binary.orbits44] at h
  change Nat.card (ShapedTypes (2^(4+5)) [4,5]) = 6709
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 4 5) + 4231 = 6709 + 4231 from h.symm)

theorem count_shape46 : Nat.card (ShapedTypes 1024 [4,6]) = 3566 := by
  have h := Binary.count_defect 4 5
  rw [Binary.orbits46, Binary.orbits45] at h
  change Nat.card (ShapedTypes (2^(4+6)) [4,6]) = 3566
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 4 6) + 10940 = 3566 + 10940 from h.symm)

theorem count_shape52 : Nat.card (ShapedTypes 128 [5,2]) = 151 := by
  have h := Binary.count_defect 5 1
  rw [Binary.orbits52, Binary.orbits51] at h
  change Nat.card (ShapedTypes (2^(5+2)) [5,2]) = 151
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 5 2) + 8 = 151 + 8 from h.symm)

theorem count_shape53 : Nat.card (ShapedTypes 256 [5,3]) = 26065 := by
  have h := Binary.count_defect 5 2
  rw [Binary.orbits53, Binary.orbits52] at h
  change Nat.card (ShapedTypes (2^(5+3)) [5,3]) = 26065
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 5 3) + 159 = 26065 + 159 from h.symm)

theorem count_shape54 : Nat.card (ShapedTypes 512 [5,4]) = 5829109 := by
  have h := Binary.count_defect 5 3
  rw [Binary.orbits54, Binary.orbits53] at h
  change Nat.card (ShapedTypes (2^(5+4)) [5,4]) = 5829109
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 5 4) + 26224 = 5829109 + 26224 from h.symm)

theorem count_shape55 : Nat.card (ShapedTypes 1024 [5,5]) = 378628831 := by
  have h := Binary.count_defect 5 4
  rw [Binary.orbits55, Binary.orbits54] at h
  change Nat.card (ShapedTypes (2^(5+5)) [5,5]) = 378628831
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 5 5) + 5855333 = 378628831 + 5855333 from h.symm)

theorem count_shape62 : Nat.card (ShapedTypes 256 [6,2]) = 433 := by
  have h := Binary.count_defect 6 1
  rw [Binary.orbits62, Binary.orbits61] at h
  change Nat.card (ShapedTypes (2^(6+2)) [6,2]) = 433
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 6 2) + 10 = 433 + 10 from h.symm)

theorem count_shape63 : Nat.card (ShapedTypes 512 [6,3]) = 2948829 := by
  have h := Binary.count_defect 6 2
  rw [Binary.orbits63, Binary.orbits62] at h
  change Nat.card (ShapedTypes (2^(6+3)) [6,3]) = 2948829
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 6 3) + 443 = 2948829 + 443 from h.symm)

theorem count_shape64 : Nat.card (ShapedTypes 1024 [6,4]) = 47698016406 := by
  have h := Binary.count_defect 6 3
  rw [Binary.orbits64, Binary.orbits63] at h
  change Nat.card (ShapedTypes (2^(6+4)) [6,4]) = 47698016406
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 6 4) + 2949272 = 47698016406 + 2949272 from h.symm)

theorem count_shape72 : Nat.card (ShapedTypes 512 [7,2]) = 1112 := by
  have h := Binary.count_defect 7 1
  rw [Binary.orbits72, Binary.orbits71] at h
  change Nat.card (ShapedTypes (2^(7+2)) [7,2]) = 1112
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 7 2) + 11 = 1112 + 11 from h.symm)

theorem count_shape73 : Nat.card (ShapedTypes 1024 [7,3]) = 726843973 := by
  have h := Binary.count_defect 7 2
  rw [Binary.orbits73, Binary.orbits72] at h
  change Nat.card (ShapedTypes (2^(7+3)) [7,3]) = 726843973
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 7 3) + 1123 = 726843973 + 1123 from h.symm)

theorem count_shape82 : Nat.card (ShapedTypes 1024 [8,2]) = 2933 := by
  have h := Binary.count_defect 8 1
  rw [Binary.orbits82, Binary.orbits81] at h
  change Nat.card (ShapedTypes (2^(8+2)) [8,2]) = 2933
  rw [card_shaped_two]
  exact Nat.add_right_cancel (show Nat.card (FormTypes 8 2) + 13 = 2933 + 13 from h.symm)


end Gruppen2048.PC
