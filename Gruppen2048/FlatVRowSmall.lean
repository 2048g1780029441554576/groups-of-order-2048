module
public import Gruppen2048.FlatVSix

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def site0 : Site := ⟨⟨0,false,false⟩,by decide +kernel,⟨0,by decide +kernel⟩⟩
theorem tiny : site0.conn ∧ ∀ a : Form, a.val < 8 →
    (site0.accepts a ↔ (18446744073709551614 : ℕ).testBit a.val = true) := by decide +kernel
#print axioms tiny
end Gruppen2048.Flat.V
