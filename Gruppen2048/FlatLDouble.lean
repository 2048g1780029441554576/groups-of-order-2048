module
public import Gruppen2048.FlatLRaw

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem tri0_1 : Triangle 0 1 := by decide +kernel
theorem tri0_2 : Triangle 0 2 := by decide +kernel

end Gruppen2048.Flat.L
