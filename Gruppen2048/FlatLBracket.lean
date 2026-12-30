module
public import Gruppen2048.FlatLRange0
public import Gruppen2048.FlatLRange1
public import Gruppen2048.FlatLRange2
public import Gruppen2048.FlatLRange3
public import Gruppen2048.FlatLRange4
public import Gruppen2048.FlatLRange5
public import Gruppen2048.FlatLRange6
public import Gruppen2048.FlatLRange7
public import Gruppen2048.FlatLRange8
public import Gruppen2048.FlatLRange9
public import Gruppen2048.FlatLRange10
public import Gruppen2048.FlatLRange11
public import Gruppen2048.FlatLRange12
public import Gruppen2048.FlatLRange13
public import Gruppen2048.FlatLRange14
public import Gruppen2048.FlatLRange15

@[expose] public section
namespace Gruppen2048.Flat.L
open scoped commutatorElement

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem dep_inv (i : I) : ∀ x : K i, dep x⁻¹ = dep x := by
  fin_cases i
  · exact ok_dep_inv_0
  · exact ok_dep_inv_1
  · exact ok_dep_inv_2
  · exact ok_dep_inv_3
  · exact ok_dep_inv_4
  · exact ok_dep_inv_5
  · exact ok_dep_inv_6
  · exact ok_dep_inv_7
  · exact ok_dep_inv_8
  · exact ok_dep_inv_9
  · exact ok_dep_inv_10
  · exact ok_dep_inv_11
  · exact ok_dep_inv_12
  · exact ok_dep_inv_13
  · exact ok_dep_inv_14
  · exact ok_dep_inv_15
theorem dep_sq (i : I) : ∀ x : K i, 1 ≤ dep x → min 6 (dep x+2) ≤ dep (x^2) := by
  fin_cases i
  · exact ok_dep_sq_0
  · exact ok_dep_sq_1
  · exact ok_dep_sq_2
  · exact ok_dep_sq_3
  · exact ok_dep_sq_4
  · exact ok_dep_sq_5
  · exact ok_dep_sq_6
  · exact ok_dep_sq_7
  · exact ok_dep_sq_8
  · exact ok_dep_sq_9
  · exact ok_dep_sq_10
  · exact ok_dep_sq_11
  · exact ok_dep_sq_12
  · exact ok_dep_sq_13
  · exact ok_dep_sq_14
  · exact ok_dep_sq_15
theorem dep_act (i : I) : ∀ x : K i, ∀ t, 1 ≤ dep x →
    min 6 (dep x+1) ≤ dep (x*(act t x)⁻¹) := by
  fin_cases i
  · exact ok_dep_act_0
  · exact ok_dep_act_1
  · exact ok_dep_act_2
  · exact ok_dep_act_3
  · exact ok_dep_act_4
  · exact ok_dep_act_5
  · exact ok_dep_act_6
  · exact ok_dep_act_7
  · exact ok_dep_act_8
  · exact ok_dep_act_9
  · exact ok_dep_act_10
  · exact ok_dep_act_11
  · exact ok_dep_act_12
  · exact ok_dep_act_13
  · exact ok_dep_act_14
  · exact ok_dep_act_15
theorem odd_right (i : I) : ∀ x : K i, ∀ k,
    oddZ (x*gen k) = (oddZ x ^^ oddZ (gen k : K i)) := by
  fin_cases i
  · exact ok_odd_right_0
  · exact ok_odd_right_1
  · exact ok_odd_right_2
  · exact ok_odd_right_3
  · exact ok_odd_right_4
  · exact ok_odd_right_5
  · exact ok_odd_right_6
  · exact ok_odd_right_7
  · exact ok_odd_right_8
  · exact ok_odd_right_9
  · exact ok_odd_right_10
  · exact ok_odd_right_11
  · exact ok_odd_right_12
  · exact ok_odd_right_13
  · exact ok_odd_right_14
  · exact ok_odd_right_15
theorem odd_act (i : I) : ∀ x : K i, ∀ t, oddZ (act t x) = oddZ x := by
  fin_cases i
  · exact ok_odd_act_0
  · exact ok_odd_act_1
  · exact ok_odd_act_2
  · exact ok_odd_act_3
  · exact ok_odd_act_4
  · exact ok_odd_act_5
  · exact ok_odd_act_6
  · exact ok_odd_act_7
  · exact ok_odd_act_8
  · exact ok_odd_act_9
  · exact ok_odd_act_10
  · exact ok_odd_act_11
  · exact ok_odd_act_12
  · exact ok_odd_act_13
  · exact ok_odd_act_14
  · exact ok_odd_act_15
theorem odd_dep (i : I) : ∀ x : K i, oddZ x = false ↔ 1 ≤ dep x := by
  fin_cases i
  · exact ok_odd_dep_0
  · exact ok_odd_dep_1
  · exact ok_odd_dep_2
  · exact ok_odd_dep_3
  · exact ok_odd_dep_4
  · exact ok_odd_dep_5
  · exact ok_odd_dep_6
  · exact ok_odd_dep_7
  · exact ok_odd_dep_8
  · exact ok_odd_dep_9
  · exact ok_odd_dep_10
  · exact ok_odd_dep_11
  · exact ok_odd_dep_12
  · exact ok_odd_dep_13
  · exact ok_odd_dep_14
  · exact ok_odd_dep_15
theorem dep_last (i : I) : ∀ x : K i, 6 ≤ dep x → x = 1 := by
  fin_cases i
  · exact ok_dep_last_0
  · exact ok_dep_last_1
  · exact ok_dep_last_2
  · exact ok_dep_last_3
  · exact ok_dep_last_4
  · exact ok_dep_last_5
  · exact ok_dep_last_6
  · exact ok_dep_last_7
  · exact ok_dep_last_8
  · exact ok_dep_last_9
  · exact ok_dep_last_10
  · exact ok_dep_last_11
  · exact ok_dep_last_12
  · exact ok_dep_last_13
  · exact ok_dep_last_14
  · exact ok_dep_last_15
theorem dep_mul (i : I) : ∀ x y : K i, 1 ≤ dep x → 1 ≤ dep y →
    min (dep x) (dep y) ≤ dep (x*y) := by
  fin_cases i
  · exact ok_dep_mul_0
  · exact ok_dep_mul_1
  · exact ok_dep_mul_2
  · exact ok_dep_mul_3
  · exact ok_dep_mul_4
  · exact ok_dep_mul_5
  · exact ok_dep_mul_6
  · exact ok_dep_mul_7
  · exact ok_dep_mul_8
  · exact ok_dep_mul_9
  · exact ok_dep_mul_10
  · exact ok_dep_mul_11
  · exact ok_dep_mul_12
  · exact ok_dep_mul_13
  · exact ok_dep_mul_14
  · exact ok_dep_mul_15
theorem dep_gen (i : I) : ∀ x : K i, ∀ j, 1 ≤ dep x →
    min 6 (dep x+1) ≤ dep ⁅x,(gen j : K i)⁆ := by
  fin_cases i
  · exact ok_dep_gen_0
  · exact ok_dep_gen_1
  · exact ok_dep_gen_2
  · exact ok_dep_gen_3
  · exact ok_dep_gen_4
  · exact ok_dep_gen_5
  · exact ok_dep_gen_6
  · exact ok_dep_gen_7
  · exact ok_dep_gen_8
  · exact ok_dep_gen_9
  · exact ok_dep_gen_10
  · exact ok_dep_gen_11
  · exact ok_dep_gen_12
  · exact ok_dep_gen_13
  · exact ok_dep_gen_14
  · exact ok_dep_gen_15
theorem deep₁ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 1 ≤ dep x →
    2 ≤ dep x ∨ 2 ≤ dep (x*g₁ i a) ∨ 2 ≤ dep (x*z^2) ∨ 2 ≤ dep (x*g₁ i a*z^2) := by
  fin_cases i
  · exact ok_deep₁_0
  · exact ok_deep₁_1
  · exact ok_deep₁_2
  · exact ok_deep₁_3
  · exact ok_deep₁_4
  · exact ok_deep₁_5
  · exact ok_deep₁_6
  · exact ok_deep₁_7
  · exact ok_deep₁_8
  · exact ok_deep₁_9
  · exact ok_deep₁_10
  · exact ok_deep₁_11
  · exact ok_deep₁_12
  · exact ok_deep₁_13
  · exact ok_deep₁_14
  · exact ok_deep₁_15
theorem deep₂ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 2 ≤ dep x →
    3 ≤ dep x ∨ 3 ≤ dep (x*g₂ i a) := by
  fin_cases i
  · exact ok_deep₂_0
  · exact ok_deep₂_1
  · exact ok_deep₂_2
  · exact ok_deep₂_3
  · exact ok_deep₂_4
  · exact ok_deep₂_5
  · exact ok_deep₂_6
  · exact ok_deep₂_7
  · exact ok_deep₂_8
  · exact ok_deep₂_9
  · exact ok_deep₂_10
  · exact ok_deep₂_11
  · exact ok_deep₂_12
  · exact ok_deep₂_13
  · exact ok_deep₂_14
  · exact ok_deep₂_15
theorem deep₃ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 3 ≤ dep x →
    4 ≤ dep x ∨ 4 ≤ dep (x*g₃ i a) := by
  fin_cases i
  · exact ok_deep₃_0
  · exact ok_deep₃_1
  · exact ok_deep₃_2
  · exact ok_deep₃_3
  · exact ok_deep₃_4
  · exact ok_deep₃_5
  · exact ok_deep₃_6
  · exact ok_deep₃_7
  · exact ok_deep₃_8
  · exact ok_deep₃_9
  · exact ok_deep₃_10
  · exact ok_deep₃_11
  · exact ok_deep₃_12
  · exact ok_deep₃_13
  · exact ok_deep₃_14
  · exact ok_deep₃_15
theorem deep₄ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 4 ≤ dep x →
    5 ≤ dep x ∨ 5 ≤ dep (x*g₄ i a) := by
  fin_cases i
  · exact ok_deep₄_0
  · exact ok_deep₄_1
  · exact ok_deep₄_2
  · exact ok_deep₄_3
  · exact ok_deep₄_4
  · exact ok_deep₄_5
  · exact ok_deep₄_6
  · exact ok_deep₄_7
  · exact ok_deep₄_8
  · exact ok_deep₄_9
  · exact ok_deep₄_10
  · exact ok_deep₄_11
  · exact ok_deep₄_12
  · exact ok_deep₄_13
  · exact ok_deep₄_14
  · exact ok_deep₄_15
theorem deep₅ (i : I) : ∀ a, bval i a = true → ∀ x : K i, 5 ≤ dep x →
    x = 1 ∨ x = g₅ i a := by
  fin_cases i
  · exact ok_deep₅_0
  · exact ok_deep₅_1
  · exact ok_deep₅_2
  · exact ok_deep₅_3
  · exact ok_deep₅_4
  · exact ok_deep₅_5
  · exact ok_deep₅_6
  · exact ok_deep₅_7
  · exact ok_deep₅_8
  · exact ok_deep₅_9
  · exact ok_deep₅_10
  · exact ok_deep₅_11
  · exact ok_deep₅_12
  · exact ok_deep₅_13
  · exact ok_deep₅_14
  · exact ok_deep₅_15
theorem pack_ok (i : I) : ∀ n : Fin 7, 1 ≤ n.val → ∀ j : Fin (qty n.val),
    n.val ≤ dep (pack i n.val j) ∧ unpack n.val (pack i n.val j) = j := by
  fin_cases i
  · exact ok_pack_ok_0
  · exact ok_pack_ok_1
  · exact ok_pack_ok_2
  · exact ok_pack_ok_3
  · exact ok_pack_ok_4
  · exact ok_pack_ok_5
  · exact ok_pack_ok_6
  · exact ok_pack_ok_7
  · exact ok_pack_ok_8
  · exact ok_pack_ok_9
  · exact ok_pack_ok_10
  · exact ok_pack_ok_11
  · exact ok_pack_ok_12
  · exact ok_pack_ok_13
  · exact ok_pack_ok_14
  · exact ok_pack_ok_15
theorem unpack_ok (i : I) : ∀ n : Fin 7, 1 ≤ n.val → ∀ x : K i,
    n.val ≤ dep x → pack i n.val (unpack n.val x) = x := by
  fin_cases i
  · exact ok_unpack_ok_0
  · exact ok_unpack_ok_1
  · exact ok_unpack_ok_2
  · exact ok_unpack_ok_3
  · exact ok_unpack_ok_4
  · exact ok_unpack_ok_5
  · exact ok_unpack_ok_6
  · exact ok_unpack_ok_7
  · exact ok_unpack_ok_8
  · exact ok_unpack_ok_9
  · exact ok_unpack_ok_10
  · exact ok_unpack_ok_11
  · exact ok_unpack_ok_12
  · exact ok_unpack_ok_13
  · exact ok_unpack_ok_14
  · exact ok_unpack_ok_15

end Gruppen2048.Flat.L
