module

public import Gruppen2048.PcSixUpper11
public import Gruppen2048.PcSixParents
public import Gruppen2048.PcSixBlock0
public import Gruppen2048.PcSixBlock36
public import Gruppen2048.PcSixBlock37
public import Gruppen2048.PcSixBlock96
public import Gruppen2048.PcSixBlock98
public import Gruppen2048.PcSixBlock112

/-! Masken der letzten Schichten für das Profil [2,2,2,1,2,2]. -/

@[expose] public section

namespace Gruppen2048.PC.SixLast

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem distinct : final11.Pairwise (DistinctAt [2,2,2,1,2,2]) :=
  layer_join (p := [2,2,2,1,2]) (k := 2) (css := [group11_0, group11_36, group11_37, group11_96, group11_98, group11_112]) (
    .cons block11_0 (
    .cons block11_36 (
    .cons block11_37 (
    .cons block11_96 (
    .cons block11_98 (
    .cons block11_112 (
    .nil))))))) apart9

theorem exact_six_last : profileCount [2,2,2,1,2,2] = 232 :=
  reduced11.count_eq (by decide) (by decide) distinct

end Gruppen2048.PC.SixLast
