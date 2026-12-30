module
public import Gruppen2048.FlatLCert

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem move0_0 : ∀ k : Fin 11, Check 0 ⟨k.val+0,by omega⟩ ∧ IsMove 0 ⟨k.val+0,by omega⟩ := by decide +kernel

end Gruppen2048.Flat.L
