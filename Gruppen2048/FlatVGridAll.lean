module
public import Gruppen2048.FlatVGridPilot

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
theorem grid0all : grid0.Checked geo0 :=
  Grid.ValidRange.join grid0first (by decide +kernel : grid0.ValidRange geo0 8 44)
theorem grid3all : grid3.Checked geo3 := by decide +kernel
theorem grid16all : grid16.Checked geo16 := by decide +kernel
theorem grid19all : grid19.Checked geo19 := by decide +kernel

theorem grid_all (i : Index) : (grids i).Checked (geometry i) := by
  unfold grids geometry
  cases i.rho <;> cases i.old.val.testBit 0
  · exact grid0all
  · exact grid3all
  · exact grid16all
  exact grid19all

#print axioms grid_all
end Gruppen2048.Flat.V
