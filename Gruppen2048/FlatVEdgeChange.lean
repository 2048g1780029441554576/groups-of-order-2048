module
public import Gruppen2048.FlatVEdgePilot

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

set_option maxHeartbeats 26000000
set_option maxRecDepth 8192

def pilot2 : Point := ⟨site0,2,(rowOK.2 _).mpr (by decide +kernel),rowOK.1⟩
def site66 : Site := ⟨⟨0,false,false⟩,by decide +kernel,⟨66,by decide +kernel⟩⟩
def pilot66 : Point := ⟨site66,8,by decide +kernel,by decide +kernel⟩
def swapZ : ProofRow := ⟨1,288,128,256,1024,512⟩
theorem swapZ_checked : swapZ.check (pilot66,0) (pilot2,0) := by decide +kernel

theorem swapZ_band (b : Form) :
    label (pilot66,change6 0 (swapZ.cols.pull site66 (unpack6 b))) = label (pilot2,b) :=
  (swapZ.use swapZ_checked).all b

#print axioms swapZ_band
end Gruppen2048.Flat.V
