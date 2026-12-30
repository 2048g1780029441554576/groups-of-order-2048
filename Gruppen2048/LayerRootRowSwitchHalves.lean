module

public import Gruppen2048.LayerRootRowSwitchPull

/-! Project a packed pair of extension rows to the four dependency tests. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Third.Wide Switch Eval

variable {m n : ℕ}

def low (m t : ℕ) := t % 2^m
def high (m t : ℕ) := t >>> m
def diff (m t : ℕ) := low m t ^^^ high m t

theorem entry (g : ℕ → ℕ) (hg : g 0 = 0) (rs : List ℕ) (i : ℕ) :
    (rs.map g)[i]?.getD 0 = g (rs[i]?.getD 0) := by
  rw [List.getElem?_map]
  cases rs[i]? <;> simp [hg]

theorem left_entry (rs : List ℕ) (x : Vec n) (i : Fin m) :
    matrix m n (rs.map (low m)) x i = matrix (m+m) n rs x (Fin.castAdd m i) := by
  simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,col,
    entry _ (show low m 0 = 0 by simp [low]),low,unpack,Nat.testBit_mod_two_pow,
    decide_eq_true i.isLt,Bool.true_and,Fin.val_castAdd]

theorem right_entry (rs : List ℕ) (x : Vec n) (i : Fin m) :
    matrix m n (rs.map (high m)) x i = matrix (m+m) n rs x (Fin.natAdd m i) := by
  simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,col,
    entry _ (show high m 0 = 0 by simp [high]),high,unpack,Nat.testBit_shiftRight,Fin.val_natAdd]

theorem diff_eq (rs : List ℕ) (x : Vec n) :
    matrix m n (rs.map (diff m)) x = 0 ↔
      matrix m n (rs.map (low m)) x = matrix m n (rs.map (high m)) x := by
  have he : matrix m n (rs.map (diff m)) x =
      matrix m n (rs.map (low m)) x + matrix m n (rs.map (high m)) x := by
    change (∑ i, x i • col m (rs.map (diff m)) i.val) =
      (∑ i, x i • col m (rs.map (low m)) i.val) + (∑ i, x i • col m (rs.map (high m)) i.val)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_add,col,col,col,entry _ (show diff m 0 = 0 by simp [diff,low,high]),
      entry _ (show low m 0 = 0 by simp [low]),entry _ (show high m 0 = 0 by simp [high]),
      diff,unpack_xor]
  rw [he]
  exact ⟨fun h => add_right_cancel (h.trans (twice _).symm),fun h => by rw [h,twice]⟩

theorem both_eq (rs : List ℕ) (x : Vec n) :
    matrix (m+m) n rs x = 0 ↔
      matrix m n (rs.map (low m)) x = 0 ∧ matrix m n (rs.map (high m)) x = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => by rw [left_entry,h]; rfl,funext fun i => by rw [right_entry,h]; rfl⟩
  · rintro ⟨hl,hr⟩
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      rw [← left_entry,hl]
      rfl
    · intro i
      rw [← right_entry,hr]
      rfl

#print axioms diff_eq
#print axioms both_eq

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
