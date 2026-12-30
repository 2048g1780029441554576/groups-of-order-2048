module
public import Gruppen2048.FlatVGrids

@[expose] public section
namespace Gruppen2048.Flat.V
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem grid0first : grid0.ValidRange geo0 0 8 := by decide +kernel
#print axioms grid0first

end Gruppen2048.Flat.V
