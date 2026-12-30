module
public import Gruppen2048.FlatObstruction
@[expose] public section
namespace Gruppen2048.Flat.Table
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem all3 : ∀ g l, test3 g l = true := by decide +kernel
theorem all4 : ∀ k g e l, test4 k g e l = true := by decide +kernel
end Gruppen2048.Flat.Table
