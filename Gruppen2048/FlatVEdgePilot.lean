module
public import Gruppen2048.FlatVRowFull
public import Gruppen2048.FlatVEdge

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

def pilot1 : Point := ⟨site0,1,(rowOK.2 _).mpr (by decide +kernel),rowOK.1⟩
def pilot5 : Point := ⟨site0,5,(rowOK.2 _).mpr (by decide +kernel),rowOK.1⟩
def shear : ProofRow := ⟨1,32,128,256,768,1024⟩
theorem shear_checked : shear.check (pilot5,0) (pilot1,0) := by decide +kernel

theorem pilot_band (b : Form) :
    label (pilot5,change6 0 (shear.cols.pull site0 (unpack6 b))) = label (pilot1,b) :=
  (shear.use shear_checked).all b

#print axioms pilot_band
end Gruppen2048.Flat.V
