module

public import Gruppen2048.CubicWideNumeric

/-! The packed matrix of a block change in prefix and suffix coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

variable {r n : ℕ}

def coords (r n : ℕ) : Split (r+n) r n where
  toEquiv := (Fin.appendEquiv r n).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coords_left (i : Fin r) :
    coords r n (unit (Fin.castAdd n i)) = (unit i,0) := by
  apply Prod.ext
  · funext j
    change unit (Fin.castAdd n i) (Fin.castAdd n j) = unit i j
    simp [unit]
  · funext j
    change unit (Fin.castAdd n i) (Fin.natAdd r j) = 0
    exact ite_eq_right (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)

theorem coords_right (i : Fin n) :
    coords r n (unit (Fin.natAdd r i)) = (0,unit i) := by
  apply Prod.ext
  · funext j
    change unit (Fin.natAdd r i) (Fin.castAdd n j) = 0
    exact ite_eq_right (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
  · funext j
    change unit (Fin.natAdd r i) (Fin.natAdd r j) = unit i j
    simp [unit]

theorem coords_word (x y : ℕ) (hx : x < 2^r) :
    coords r n (unpack (r+n) (x ^^^ (y <<< r))) = (unpack r x,unpack n y) := by
  rw [unpack_xor,map_add]
  apply Prod.ext
  · funext i
    change unpack (r+n) x (Fin.castAdd n i) + unpack (r+n) (y <<< r) (Fin.castAdd n i) =
      unpack r x i
    simp [unpack,Nat.testBit_shiftLeft,not_le.mpr i.isLt]
  · funext j
    change unpack (r+n) x (Fin.natAdd r j) + unpack (r+n) (y <<< r) (Fin.natAdd r j) =
      unpack n y j
    have hz := Nat.testBit_lt_two_pow (hx.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right r j.val)))
    simp [unpack,Nat.testBit_shiftLeft,hz]

theorem lowerOf_apply (b : ℕ) (i : Fin r) :
    lowerOf r n b (unit i) = unpack n ((b >>> (n*i.val)) % 2^n) := by
  funext j
  rw [← lowerCodec_apply,lowerOf,LinearEquiv.apply_symm_apply,mod_unpacked]
  simp only [unpack,finProdFinEquiv_apply_val,Nat.testBit_shiftRight,Nat.add_comm j.val]

theorem columns_get (as cs : List ℕ) (b : ℕ) (i : Fin (r+n)) :
    (columns r n as cs b)[i.val]! =
      if i.val < r then as[i.val]! ^^^ (((b >>> (n*i.val)) % 2^n) <<< r)
      else cs[i.val-r]! <<< r := by
  have hi : i.val < (List.range (r+n)).length := by simp
  rw [columns,map_bang _ hi,show (List.range (r+n))[i.val]! = i.val by simp]

theorem columns_ok {a : First r} {c : First n} {as cs : List ℕ}
    (ha : Encodes a as) (hc : Encodes c cs) (b : ℕ) :
    Encodes (block (coords r n) a c (lowerOf r n b)) (columns r n as cs b) := by
  have ha' (i : Fin r) : as[i.val]! < 2^r := by
    have hi := lt_of_lt_of_eq i.isLt ha.1.symm
    rw [getElem!_pos as i.val hi]
    exact ha.2.1 _ (List.getElem_mem hi)
  have hc' (i : Fin n) : cs[i.val]! < 2^n := by
    have hi := lt_of_lt_of_eq i.isLt hc.1.symm
    rw [getElem!_pos cs i.val hi]
    exact hc.2.1 _ (List.getElem_mem hi)
  have hs {x : ℕ} (hx : x < 2^n) : x <<< r < 2^(r+n) := by
    rw [Nat.shiftLeft_eq,Nat.add_comm r,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
  refine ⟨by simp [columns],?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    split
    · next h =>
        exact Nat.xor_lt_two_pow ((ha' ⟨i,h⟩).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right r n)))
          (hs (Nat.mod_lt _ (Nat.two_pow_pos _)))
    · next h => exact hs (hc' ⟨i-r,by omega⟩)
  · intro i
    apply (coords r n).injective
    rw [block_apply,columns_get]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [coords_left,Fin.val_castAdd,ite_eq_left j.isLt,map_zero,add_zero]
      rw [coords_word _ _ (ha' j),ha.2.2,lowerOf_apply]
    · have hnot : ¬ r + _ < r := Nat.not_lt_of_ge (Nat.le_add_right r j.val)
      simp only [coords_right,Fin.val_natAdd,ite_eq_right hnot,Nat.add_sub_cancel_left,
        map_zero,zero_add]
      simpa only [Nat.zero_xor,unpack_zero,hc.2.2] using
        (coords_word (n := n) 0 cs[j.val]! (Nat.two_pow_pos r)).symm

#print axioms columns_ok

end Gruppen2048.Binary.Third.Wide.Three
