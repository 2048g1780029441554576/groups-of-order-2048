module
public import Gruppen2048.FlatLCert
public import Gruppen2048.FlatLDepth

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


open Binary Chain PC
open scoped commutatorElement

variable {i : I}
def primeW (x : K i) := x.x.val < 32 ∧ x.x.val % 2 = 1
instance (x : K i) : Decidable (primeW x) := by unfold primeW; infer_instance

theorem raw : ∀ i, dep (r : K i) = 2 ∧ dep (u : K i) = 3 ∧ dep (w : K i) = 1 ∧
    (w : K i)^2 = u ∧ oddZ (z : K i) = true := by decide +kernel

theorem identify : ∀ i, ∀ k : K i, ∀ t,
    (dep (br u k t) < 5 ↔ oddZ k = true) ∧
    (oddZ k = true → (dep (br r k t) < 4 ↔ cval i t = false)) := by
  intro i
  fin_cases i <;> decide +kernel

theorem w_case : ∀ i, ∀ k : K i, 1 ≤ dep k → dep (k^2) = 3 → primeW k := by decide +kernel
theorem good_w : ∀ i, ∀ a : K i, primeW a →
    1 ≤ dep a ∧ 5 ≤ dep ⁅(r : K i),a⁆ ∧ dep ⁅a,(z : K i)⁆ = 2 := by decide +kernel

theorem pair_good : ∀ i m, primeW (W i m) ∧ oddZ (Z i m) = true := by decide +kernel

theorem moveW : ∀ i, ∀ k : K i, primeW k → ∃ m, W i m = k ∧ Z i m = z ∧ Y m = 0 := by
  intro i k h
  exact ⟨⟨k.x.val/2,by omega⟩, (by decide +kernel : ∀ i, ∀ x : K i, primeW x →
    let m : Move := ⟨x.x.val/2,by clear * - x; omega⟩
    ; W i m = x ∧ Z i m = z ∧ Y m = 0) i k h⟩
def zIndex (x : K i) : Move := ⟨16+x.x.val%32+32*(x.x.val/64),by omega⟩
theorem moveZ : ∀ i, ∀ k : K i, oddZ k = true → ∃ m, Z i m = k ∧ Y m = 0 := by
  have hh : ∀ i, ∀ k : K i, oddZ k = true → Z i (zIndex k) = k ∧ Y (zIndex k) = 0 := by
    decide +kernel
  exact fun i k h => ⟨_,hh i k h⟩
theorem moveY : ∀ t, ∃ m, t = Y m := by decide +kernel

end Gruppen2048.Flat.L
