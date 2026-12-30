module

public import Gruppen2048.LayerRootRowSwitchAffine
public import Gruppen2048.LayerSwitchPrefix
public import Gruppen2048.CubicSupportBase

/-! Read one output bit of the recursive triangle as a sum of scalar products. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Project

open Third Third.Pairing Third.Wide Switch Switch.Products Eval

variable {m n : ℕ}

theorem bit (xs : List ℕ) (a : Fin m) (i : Fin n) :
    col m xs i.val a = unpack n (row xs a.val) i := by
  by_cases hi : i.val < xs.length
  · rw [col,List.getElem?_eq_getElem hi,Option.getD_some,row]
    simp only [unpack,pack_bit _ hi,getElem!_pos xs i.val hi]
  · have hb := (pack_bound (fun c : ℕ => c.testBit a.val) xs).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
    rw [col,List.getElem?_eq_none (le_of_not_gt hi),Option.getD_none,unpack_zero,row]
    simp only [unpack,Nat.testBit_lt_two_pow hb]
    rfl

theorem linear (xs : List ℕ) (a : Fin m) (x : Vec n) :
    matrix m n xs x a = dot (row xs a.val) x := by
  change (∑ i, x i • col m xs i.val) a = _
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,bit xs a i]; rfl

theorem shift (b : ℕ) (j : Fin n) :
    unpack (n+1) b j.succ = unpack n (b >>> 1) j := by
  simp only [unpack,Nat.testBit_shiftRight,Fin.val_succ,Nat.add_comm 1]

theorem mixed_head (p : ℕ → ℕ) (x : Vec (n+1)) :
    mixed p x = x 0 * dot (p 0 >>> 1) (Fin.tail x) +
      mixed (fun i => p (i+1) >>> 1) (Fin.tail x) := by
  unfold mixed dot
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Finset.mul_sum]
  congr 1
  · have hpos (j : Fin n) : (0 : Fin (n+1)) < j.succ := Nat.zero_lt_succ _
    simp only [lt_self_iff_false,ite_false,hpos,ite_true,zero_add,shift,mul_assoc]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero,ite_false,zero_add,Fin.succ_lt_succ_iff,Fin.val_succ,shift]
    rfl

def stripe (rs : List (List ℕ)) (a i : ℕ) := row (rs[i]?.getD []) a <<< (i+1)

theorem quad (rs : List (List ℕ)) (a : Fin m) (x : Vec n) :
    quadratic m rs n x a = mixed (stripe rs a.val) x := by
  induction n generalizing rs with
  | zero => cases rs <;> simp [quadratic,mixed]
  | succ n ih =>
    cases rs with
    | nil =>
      have hz (i : ℕ) : stripe [] a.val i = 0 := by simp [stripe,row,Binary.pack]
      simp only [mixed,hz,unpack_zero,Pi.zero_apply,mul_zero,ite_self,Finset.sum_const_zero]
      rfl
    | cons u rs =>
      have hh : stripe (u::rs) a.val 0 >>> 1 = row u a.val := by
        simp [stripe,Nat.shiftLeft_shiftRight]
      have ht : (fun i => stripe (u::rs) a.val (i+1) >>> 1) = stripe rs a.val := by
        funext i
        simp only [stripe,List.getElem?_cons_succ]
        rw [Nat.shiftLeft_add _ (i+1) 1,Nat.shiftLeft_shiftRight]
      rw [mixed_head,hh,ht,quadratic,Pi.add_apply,Pi.smul_apply,ih,linear]
      rfl

theorem project (xs : List ℕ) (rs : List (List ℕ)) (a : Fin m) (x : Vec n) :
    eval m xs rs x a = dot (row xs a.val) x + mixed (stripe rs a.val) x := by
  rw [eval,Pi.add_apply,linear,quad]

#print axioms bit
#print axioms mixed_head
#print axioms project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Project
