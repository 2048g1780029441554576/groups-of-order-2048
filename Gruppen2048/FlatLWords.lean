module
public import Gruppen2048.FlatLGroup

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


variable {i : I}

theorem phi_eq : ∀ i a, (phi a : K i) =
    w^(a.val%8)*r^(a.val/8%4)*(z^2)^(a.val/32) := by decide +kernel
theorem little_eq : ∀ i a, (little a : K i) =
    (w^2)^(a.val%4)*(r^2)^(a.val/4) := by decide +kernel
theorem phi_inv : ∀ i a, below (phi a : K i) = a.val := by decide +kernel
theorem little_inv : ∀ i a, low (little a : K i) = a.val := by decide +kernel

end Gruppen2048.Flat.L
