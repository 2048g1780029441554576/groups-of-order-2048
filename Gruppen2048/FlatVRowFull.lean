module
public import Gruppen2048.FlatVRowSmall

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
theorem rowOK : site0.Confirm 18446744073709551614 := by decide +kernel
#print axioms rowOK
end Gruppen2048.Flat.V
