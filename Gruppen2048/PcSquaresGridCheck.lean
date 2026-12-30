module

public import Gruppen2048.PcInvariantGridBase
public import Gruppen2048.PcLevels

/-!
# Prüfung der drei abelschen Endstücke in Klasse 9

Die drei Koordinatensysteme werden für jedes Wort der jeweiligen
Endpräsentation und beide Schritte in den Koordinaten geprüft.
-/

@[expose] public section

namespace Gruppen2048.PC

open Nine

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem grid88 : Grid.valid ⟨8,8⟩ (r10_15.drop 4) = true := by decide +kernel

theorem grid168 : Grid.valid ⟨16,8⟩ (r11_3.drop 4) = true := by decide +kernel

theorem grid128 : Grid.valid ⟨128,1⟩ (r11_16.drop 4) = true := by decide +kernel

end Gruppen2048.PC
