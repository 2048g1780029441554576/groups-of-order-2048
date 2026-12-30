module

public import Gruppen2048.PcSevenUpper
public import Gruppen2048.PcSevenBlock8
public import Gruppen2048.PcSevenBlock12
public import Gruppen2048.PcSevenBlock85
public import Gruppen2048.PcSevenBlock184
public import Gruppen2048.PcSevenBlock219
public import Gruppen2048.PcSevenBlock223

/-! Masken der letzten Schicht für das Profil [2,2,2,1,1,1,2]. -/

@[expose] public section

namespace Gruppen2048.PC.SevenLast

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem distinct : finalCodes.Pairwise (DistinctAt [2,2,2,1,1,1,2]) :=
  layer_join (p := [2,2,2,1,1,1]) (k := 2) (css := [group8, group12, group85, group184, group219, group223]) (
    .cons block8 (
    .cons block12 (
    .cons block85 (
    .cons block184 (
    .cons block219 (
    .cons block223 (
    .nil))))))) apart_parents

theorem exact_seven_last : profileCount [2,2,2,1,1,1,2] = 136 :=
  reduced.count_eq (by decide) (by decide) distinct

end Gruppen2048.PC.SevenLast
