module

public import Gruppen2048.PcSevenCover
public import Gruppen2048.PcSevenCross0
public import Gruppen2048.PcSevenCross1
public import Gruppen2048.PcSevenCross2
public import Gruppen2048.PcSevenCross3
public import Gruppen2048.PcSevenCross4
public import Gruppen2048.PcSevenCross5
public import Gruppen2048.PcSevenCross6
public import Gruppen2048.PcSevenCross7
public import Gruppen2048.PcSevenCross8
public import Gruppen2048.PcSevenCross9
public import Gruppen2048.PcSevenCross10
public import Gruppen2048.PcSevenCross11
public import Gruppen2048.PcSevenCross12
public import Gruppen2048.PcSevenCross13
public import Gruppen2048.PcSevenCross14
public import Gruppen2048.PcSevenCross15
public import Gruppen2048.PcSevenCross16
public import Gruppen2048.PcSevenCross17
public import Gruppen2048.PcSevenCross18
public import Gruppen2048.PcSevenCross19
public import Gruppen2048.PcSevenCross20
public import Gruppen2048.PcSevenCross21
public import Gruppen2048.PcSevenCross22
public import Gruppen2048.PcSevenCross23
public import Gruppen2048.PcSevenCross24
public import Gruppen2048.PcSevenCross25
public import Gruppen2048.PcSevenCross26
public import Gruppen2048.PcSevenCross27
public import Gruppen2048.PcSevenCross28
public import Gruppen2048.PcSevenCross29
public import Gruppen2048.PcSevenCross30
public import Gruppen2048.PcSevenCross31
public import Gruppen2048.PcSevenCross32
public import Gruppen2048.PcSevenCross33
public import Gruppen2048.PcSevenCross34
public import Gruppen2048.PcSevenCross35
public import Gruppen2048.PcSevenCross36
public import Gruppen2048.PcSevenCross37
public import Gruppen2048.PcSevenCross38
public import Gruppen2048.PcSevenCross39

/-! Masken der letzten Schicht für das Profil [2,2,2,1,1,1,2]. -/

@[expose] public section

namespace Gruppen2048.PC.SevenLast

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem reduce_quick : reduction.quickCross at11 (List.range 768) = true :=
  Batch.quickCross_of_parts cover (
    quickCross_maps_append cross0 (
    quickCross_maps_append cross1 (
    quickCross_maps_append cross2 (
    quickCross_maps_append cross3 (
    quickCross_maps_append cross4 (
    quickCross_maps_append cross5 (
    quickCross_maps_append cross6 (
    quickCross_maps_append cross7 (
    quickCross_maps_append cross8 (
    quickCross_maps_append cross9 (
    quickCross_maps_append cross10 (
    quickCross_maps_append cross11 (
    quickCross_maps_append cross12 (
    quickCross_maps_append cross13 (
    quickCross_maps_append cross14 (
    quickCross_maps_append cross15 (
    quickCross_maps_append cross16 (
    quickCross_maps_append cross17 (
    quickCross_maps_append cross18 (
    quickCross_maps_append cross19 (
    quickCross_maps_append cross20 (
    quickCross_maps_append cross21 (
    quickCross_maps_append cross22 (
    quickCross_maps_append cross23 (
    quickCross_maps_append cross24 (
    quickCross_maps_append cross25 (
    quickCross_maps_append cross26 (
    quickCross_maps_append cross27 (
    quickCross_maps_append cross28 (
    quickCross_maps_append cross29 (
    quickCross_maps_append cross30 (
    quickCross_maps_append cross31 (
    quickCross_maps_append cross32 (
    quickCross_maps_append cross33 (
    quickCross_maps_append cross34 (
    quickCross_maps_append cross35 (
    quickCross_maps_append cross36 (
    quickCross_maps_append cross37 (
    quickCross_maps_append cross38 (
    quickCross_maps_append cross39 (
    (by rfl : ([] : List Witness).all (Witness.quickCross at11 ids) = true))))))))))))))))))))))))))))))))))))))))))

end Gruppen2048.PC.SevenLast
