module
public import Gruppen2048.FlatSRepresent

/-! Die fünf Untergruppen im konkreten Kern. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open scoped commutatorElement
variable {i : I}

def dep (x : K i) : ℕ :=
  if x.x.val.testBit 4 then 0 else
  if x.x.val.testBit 5 || x.x.val.testBit 0 then 1 else
  if x.x.val.testBit 2 then 2 else
  if x.x.val.testBit 1 then 3 else
  if x.x.val.testBit 3 then 4 else 5

def oddZ (x : K i) := x.x.val.testBit 4

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem dep_inv : ∀ i, ∀ x : K i, dep x⁻¹ = dep x := by decide +kernel
theorem dep_sq : ∀ i, ∀ x : K i, 1 ≤ dep x → min 5 (dep x+2) ≤ dep (x^2) := by
  decide +kernel
theorem dep_act : ∀ i, ∀ x : K i, ∀ t, 1 ≤ dep x →
    min 5 (dep x+1) ≤ dep (x*(act t x)⁻¹) := by decide +kernel
theorem odd_right : ∀ i, ∀ x : K i, ∀ k,
    oddZ (x*gen k) = (oddZ x ^^ oddZ (gen k : K i)) := by decide +kernel
theorem odd_act : ∀ i, ∀ x : K i, ∀ t, oddZ (act t x) = oddZ x := by decide +kernel
theorem odd_corr : ∀ i a b, oddZ (corr i a b) = false := by decide +kernel
theorem odd_dep : ∀ i, ∀ x : K i, oddZ x = false ↔ 1 ≤ dep x := by decide +kernel
theorem dep_last : ∀ i, ∀ x : K i, 5 ≤ dep x → x = 1 := by decide +kernel

theorem dep_mul : ∀ i, ∀ x y : K i, 1 ≤ dep x → 1 ≤ dep y →
    min (dep x) (dep y) ≤ dep (x*y) := by decide +kernel

end Gruppen2048.Flat.S
