module
public import Gruppen2048.FlatSNorm

@[expose] public section
namespace Gruppen2048.Flat.S

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem phi_eq : ∀ i a, (phi a : K i) =
    w^(a.val%4)*r^(a.val/4%4)*(z^2)^(a.val/16) := by decide +kernel
theorem little_eq : ∀ i a, (little a : K i) =
    (w^2)^(a.val%2)*(r^2)^(a.val/2) := by decide +kernel

theorem phi_inv : ∀ i a, let x := (phi a : K i).x.val
    ; x%16+x/32*16=a.val := by decide +kernel
theorem little_inv : ∀ i a, let x := (little a : K i).x.val
    ; x/2%2+x/8*2=a.val := by decide +kernel

theorem B_test : ∀ i a, B a = false → ∃ j,
    act a ((z : K i)^2) * (z^2)⁻¹ = little j := by decide +kernel

theorem uniq : ∀ i, ∀ h : K i, ∀ a b,
    h * act a w = act b w * h →
    h * act a z = act b z * h → a = b := by decide +kernel

end Gruppen2048.Flat.S
