module
public import Gruppen2048.FlatLDepth
public import Gruppen2048.FlatLCert

@[expose] public section
namespace Gruppen2048.Flat.L
open scoped commutatorElement

class LayerFacts : Prop where
  dep_inv (i : I) : ∀ x : K i, dep x⁻¹ = dep x
  dep_sq (i : I) : ∀ x : K i, 1 ≤ dep x → min 6 (dep x+2) ≤ dep (x^2)
  dep_act (i : I) : ∀ x : K i, ∀ t, 1 ≤ dep x →
      min 6 (dep x+1) ≤ dep (x*(act t x)⁻¹)
  odd_right (i : I) : ∀ x : K i, ∀ k,
      oddZ (x*gen k) = (oddZ x ^^ oddZ (gen k : K i))
  odd_act (i : I) : ∀ x : K i, ∀ t, oddZ (act t x) = oddZ x
  odd_dep (i : I) : ∀ x : K i, oddZ x = false ↔ 1 ≤ dep x
  dep_last (i : I) : ∀ x : K i, 6 ≤ dep x → x = 1
  dep_mul (i : I) : ∀ x y : K i, 1 ≤ dep x → 1 ≤ dep y →
      min (dep x) (dep y) ≤ dep (x*y)
  dep_gen (i : I) : ∀ x : K i, ∀ j, 1 ≤ dep x →
      min 6 (dep x+1) ≤ dep ⁅x,(gen j : K i)⁆
  deep₁ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 1 ≤ dep x →
      2 ≤ dep x ∨ 2 ≤ dep (x*g₁ i a) ∨ 2 ≤ dep (x*z^2) ∨ 2 ≤ dep (x*g₁ i a*z^2)
  deep₂ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 2 ≤ dep x →
      3 ≤ dep x ∨ 3 ≤ dep (x*g₂ i a)
  deep₃ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 3 ≤ dep x →
      4 ≤ dep x ∨ 4 ≤ dep (x*g₃ i a)
  deep₄ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 4 ≤ dep x →
      5 ≤ dep x ∨ 5 ≤ dep (x*g₄ i a)
  deep₅ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 5 ≤ dep x →
      x = 1 ∨ x = g₅ i a
  pack_ok (i : I) : ∀ n : Fin 7, 1 ≤ n.val → ∀ j : Fin (qty n.val),
      n.val ≤ dep (pack i n.val j) ∧ unpack n.val (pack i n.val j) = j
  unpack_ok (i : I) : ∀ n : Fin 7, 1 ≤ n.val → ∀ x : K i,
      n.val ≤ dep x → pack i n.val (unpack n.val x) = x

class MoveFacts : Prop where
  verified (i : I) (m : Move) : Check i m ∧ IsMove i m

end Gruppen2048.Flat.L
