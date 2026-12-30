module
public import Gruppen2048.FlatWPlanes

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Planes
def tile (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^d * tile d n + 1

theorem tile_bit {x d q j n : ℕ} (hx : x < 2^d) (hq : q < d) (hj : j < n) :
    (tile d n * x).testBit (d*j+q) = x.testBit q := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tile,Nat.add_mul,one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hx]
      simp [hq]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tile,Nat.add_mul,one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hx,
        Nat.mul_succ,ite_eq_right (by omega),show d*j+d+q-d = d*j+q by omega]
      exact ih (by omega)

def lowBit (v : ℕ) : ℕ := if v.testBit 0 then 1 else 0
theorem split_tile (v n : ℕ) :
    v &&& tile 65 (n+1) = 2^65*((v >>> 65) &&& tile 65 n) + lowBit v := by
  have hb : lowBit v < 2^65 := by unfold lowBit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,tile,Nat.testBit_two_pow_mul_add _ (show 1 < 2^65 by decide),
    Nat.testBit_two_pow_mul_add _ hb]
  by_cases h : i < 65
  · rw [ite_eq_left h,ite_eq_left h]
    cases i with
    | zero => simp [lowBit];split <;> simp_all
    | succ i =>
      have ho : Nat.testBit 1 (i+1) = false := by
        rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow]
        simp
      simp only [lowBit,ho,Bool.and_false]
      split <;> simp [ho]
  · rw [ite_eq_right h,ite_eq_right h,Nat.testBit_and,Nat.testBit_shiftRight,show 65+(i-65)=i by omega]

theorem expand_bit (v : ℕ) {j n q : ℕ} (hq : q < 64) (hj : j < n) :
    ((v &&& tile 65 n)*(2^64-1)).testBit (65*j+q) = v.testBit (65*j) := by
  induction j generalizing n v with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have hb : lowBit v*(2^64-1) < 2^65 := by unfold lowBit;split <;> decide
      rw [split_tile,Nat.add_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hb,ite_eq_left (by omega)]
      cases hv : v.testBit 0 <;> simp [lowBit,hv]
      exact (Nat.testBit_two_pow_sub_one 64 q).trans (decide_eq_true hq)
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hb : lowBit v*(2^64-1) < 2^65 := by unfold lowBit;split <;> decide
      rw [split_tile,Nat.add_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hb,ite_eq_right (by omega),
        show 65*(j+1)+q-65 = 65*j+q by omega,ih _ (by omega),Nat.testBit_shiftRight,
        show 65+65*j = 65*(j+1) by omega]

def horiz (x : ℕ) := tile 65 64 * (x % 2^64)
def vert (x : ℕ) := ((tile 64 64 * (x % 2^64)) &&& tile 65 64) * (2^64-1)

theorem horiz_bit (x : ℕ) (j q : Form) :
    (horiz x).testBit (65*j.val+q.val) = x.testBit q.val := by
  rw [horiz,tile_bit (by omega) (by omega) j.isLt,Nat.testBit_mod_two_pow]
  simp [q.isLt]

theorem vert_bit (x : ℕ) (j q : Form) :
    (vert x).testBit (65*j.val+q.val) = x.testBit j.val := by
  rw [vert,expand_bit _ q.isLt j.isLt,show 65*j.val=64*j.val+j.val by omega,
    tile_bit (by omega) j.isLt j.isLt,Nat.testBit_mod_two_pow]
  simp [j.isLt]

end Planes
end Gruppen2048.Flat.V
