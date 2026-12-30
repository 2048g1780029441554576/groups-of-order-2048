module

public import Gruppen2048.CubicSmallChartSum

/-! A product of a spaced binary mask by an m-bit word is the
corresponding rank-one tensor in the quotient coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Packed Wide

variable {h m t : ℕ}

theorem blocks_bit {y : ℕ} (hy : y < 2^m) (v : Vec h) (j : Fin h) (p : Fin m) :
    (blocks m v * y).testBit (p.val + m*j.val) = if v j = 1 then y.testBit p.val else false := by
  induction h with
  | zero => exact Fin.elim0 j
  | succ h ih =>
    let w : Vec h := fun a => v a.succ
    have he : blocks m v * y =
        2^m * (blocks m w * y) + (if v 0 = 1 then y else 0) := by
      have hh : blocks m v = (if v 0 = 1 then 1 else 0) + blocks m w * 2^m := by
        rw [blocks, List.ofFn_succ, List.foldr_cons]
        rfl
      rw [hh, add_mul, add_comm, mul_comm (blocks m w), mul_assoc]
      split <;> simp
    have ht : (if v 0 = 1 then y else 0) < 2^m := by split <;> omega
    rw [he, Nat.testBit_two_pow_mul_add _ ht]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, mul_zero, add_zero, ite_eq_left p.isLt]
      split <;> simp
    | succ j =>
      rw [Fin.val_succ, Nat.mul_succ, ← add_assoc, ite_eq_right (by omega),
        Nat.add_sub_cancel, ih w j]

theorem blocks_unpack {y : ℕ} (hy : y < 2^m) (v : Vec h) (j : Fin h) (p : Fin m) :
    unpack (h*m) (blocks m v * y) (finProdFinEquiv (j,p)) = v j * unpack m y p := by
  rw [unpack, finProdFinEquiv_apply_val, blocks_bit hy]
  rcases scalar_cases (v j) with he | he <;> simp [he, unpack]

theorem mix_apply (v : Fin t → Vec h) (ys : Fin t → ℕ) (hy : ∀ a, ys a < 2^m)
    (j : Fin h) (p : Fin m) :
    unpack (h*m) (mix (List.ofFn (fun a => blocks m (v a))) (List.ofFn ys))
        (finProdFinEquiv (j,p)) = ∑ a, v a j * unpack m (ys a) p := by
  induction t with
  | zero => simp [mix]
  | succ t ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := ys), mix, unpack_xor, Pi.add_apply,
      blocks_unpack (hy 0), Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih (fun a => v a.succ) (fun a => ys a.succ) (fun a => hy a.succ))

#print axioms mix_apply

end Gruppen2048.Binary.Third.Small
