module
public import Gruppen2048.FlatSDepth

@[expose] public section
namespace Gruppen2048.Flat.S
open scoped commutatorElement

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem dep_gen : ∀ i, ∀ x : K i, ∀ j, 1 ≤ dep x →
    min 5 (dep x+1) ≤ dep ⁅x,(gen j : K i)⁆ := by decide +kernel

variable {i : I}

def g₁ (i : I) (a : U) : K i := act a z * z⁻¹
def g₂ (i : I) (a : U) := ⁅g₁ i a,(z : K i)⁆
def g₃ (i : I) (a : U) := ⁅g₂ i a,(z : K i)⁆
def g₄ (i : I) (a : U) := ⁅g₃ i a,(z : K i)⁆

theorem deep₁ : ∀ i, ∀ a, B a = true → ∀ x : K i, 1 ≤ dep x →
    2 ≤ dep x ∨ 2 ≤ dep (x*g₁ i a) ∨ 2 ≤ dep (x*z^2) ∨ 2 ≤ dep (x*g₁ i a*z^2) := by
  decide +kernel
theorem deep₂ : ∀ i, ∀ a, B a = true → ∀ x : K i, 2 ≤ dep x →
    3 ≤ dep x ∨ 3 ≤ dep (x*g₂ i a) := by decide +kernel
theorem deep₃ : ∀ i, ∀ a, B a = true → ∀ x : K i, 3 ≤ dep x →
    4 ≤ dep x ∨ 4 ≤ dep (x*g₃ i a) := by decide +kernel
theorem deep₄ : ∀ i, ∀ a, B a = true → ∀ x : K i, 4 ≤ dep x →
    x = 1 ∨ x = g₄ i a := by decide +kernel

def qty (n : ℕ) := if n = 1 then 32 else 2^(5-n)
def pack (i : I) (n : ℕ) (j : Fin (qty n)) : K i :=
  elt (match n with
    | 1 => j.val+16*(j.val/16)
    | 2 => j.val*2
    | 3 => j.val%2*2+j.val/2*8
    | 4 => j.val*8
    | _ => 0)
def unpack (n : ℕ) (x : K i) : Fin (qty n) :=
  let v := x.x.val
  let k := match n with
    | 1 => v%16+16*(v/32)
    | 2 => v/2
    | 3 => v/2%2+v/8*2
    | 4 => v/8
    | _ => 0
  ⟨k%qty n,Nat.mod_lt _ (by unfold qty; split <;> positivity)⟩

theorem pack_ok : ∀ i, ∀ n : Fin 6, 1 ≤ n.val → ∀ j : Fin (qty n.val),
    n.val ≤ dep (pack i n.val j) ∧ unpack n.val (pack i n.val j) = j := by decide +kernel
theorem unpack_ok : ∀ i, ∀ n : Fin 6, 1 ≤ n.val → ∀ x : K i,
    n.val ≤ dep x → pack i n.val (unpack n.val x) = x := by decide +kernel

end Gruppen2048.Flat.S
