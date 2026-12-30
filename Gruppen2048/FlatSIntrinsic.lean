module
public import Gruppen2048.FlatSSeries

/-! Charakterisierung der zulässigen Kernpaare in den Modellen. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open scoped commutatorElement
open Binary Chain PC
variable {i : I} {d : ℕ}

def br (x k : K i) (t : U) := x*k*(act t x)⁻¹*k⁻¹
def primeW (x : K i) := x.x.val < 16 ∧ x.x.val % 2 = 1

instance (x : K i) : Decidable (primeW x) := by unfold primeW; infer_instance

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem raw : ∀ i, dep (r : K i) = 2 ∧ dep (u : K i) = 3 ∧ dep (w : K i) = 1 ∧
    (w : K i)^2 = u ∧ (r : K i)^2 = v ∧
    ⁅(r : K i),(w : K i)⁆ = 1 ∧ dep ⁅(r : K i),(z : K i)⁆ = 3 ∧
    ⁅(u : K i),(z : K i)⁆ = v ∧
    ((z : K i)^2)^2 = (if i.val.testBit 1 then v else 1) ∧
    ⁅(r : K i),(z : K i)⁆ = (if i.val.testBit 0 then u else u*v) := by decide +kernel

theorem identify : ∀ i, ∀ k : K i, ∀ t,
    (br u k t ≠ 1 ↔ oddZ k = true) ∧
    (oddZ k = true → (dep (br r k t) < 4 ↔ C t = false)) := by decide +kernel

theorem next₂ : ∀ i, ∀ a : K i, dep a = 2 → a = r ∨ 3 ≤ dep (a*r⁻¹) := by decide +kernel
theorem next₃ : ∀ i, ∀ a : K i, dep a = 3 → a = u ∨ 4 ≤ dep (a*u⁻¹) := by decide +kernel

theorem w_test : ∀ i, ∀ a : K i, 1 ≤ dep a → ⁅(r : K i),a⁆ = 1 →
    (dep (a^2) = 3 ↔ primeW a) := by decide +kernel

theorem good_w : ∀ i, ∀ a : K i, primeW a →
    1 ≤ dep a ∧ ⁅(r : K i),a⁆ = 1 ∧ dep (a^2) = 3 ∧
      (∀ k : K i, oddZ k = true → ∀ t, C t = false → dep (br a k t) = 2) := by
  decide +kernel

end Gruppen2048.Flat.S
