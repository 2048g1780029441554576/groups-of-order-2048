module

public import Gruppen2048.PcSevenMaps

/-! Masken der letzten Schicht für das Profil [2,2,2,1,1,1,2]. -/

@[expose] public section

namespace Gruppen2048.PC.SevenLast

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem at11_all : (List.range 768).map at11 = level11 := by decide +kernel
theorem final_eq : finalCodes = ids.map at11 := by decide +kernel
theorem cover : reduction.coverCheck (List.range 768) = true := by decide +kernel

end Gruppen2048.PC.SevenLast
