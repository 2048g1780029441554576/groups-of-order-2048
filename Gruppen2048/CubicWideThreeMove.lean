module

public import Gruppen2048.CubicWideThree

/-! Working with the inverse change lets the evaluator read the dual
columns directly from the rows of the given block matrix. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d m : ℕ} {s : Family d 2}

def transpose (d : ℕ) (ps : List ℕ) := (List.range d).map (row ps)

theorem transpose_dual {P : First d} {ps : List ℕ} (hp : Encodes P ps) :
    DualColumns P⁻¹ (transpose d ps) := by
  refine ⟨by simp [transpose],?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    unfold row
    exact lt_of_lt_of_eq (pack_bound _ ps) (congrArg (fun k : ℕ => 2^k) hp.1)
  · intro i
    have hi : i.val < (List.range d).length := by simp
    rw [transpose,map_bang _ hi,show (List.range d)[i.val]! = i.val by simp]
    apply unpack_inj (k := d) _ (covec_bound _)
    · funext j
      rw [covec_unpack]
      change (if (pack (fun c : ℕ => c.testBit i.val) ps).testBit j.val then (1 : F) else 0) =
        P (unit j) i
      rw [pack_bit _ (lt_of_lt_of_eq j.isLt hp.1.symm),hp.2.2]
      rfl
    · unfold row
      exact lt_of_lt_of_eq (pack_bound _ ps) (congrArg (fun k : ℕ => 2^k) hp.1)

namespace Three

variable (R : Shared s)

theorem admits (P : First d) (Q : First 2) (Z : First 3)
    (hl : ∀ x, R.l (P x) = R.l x) (hw : ∀ x, R.w (P x) = Q (R.w x))
    (hz : ∀ v w, Z (product (Q v) (Q w)) = product v w) :
    (model R).Admits (model R) (P⁻¹,Q⁻¹,Z) := by
  have hs (v : Vec 2) : Z (square (Q v)) = square v := by
    rw [← product_self,← product_self,hz]
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := P.surjective x
    change Q.symm (quad s (P x)) = quad s (P.symm (P x))
    rw [P.symm_apply_apply,R.quad_eq,R.quad_eq,hl,hw,map_smul,Q.symm_apply_apply]
  · intro v
    obtain ⟨v,rfl⟩ := Q.surjective v
    change Z (square (Q v)) = square (Q.symm (Q v))
    rw [hs,Q.symm_apply_apply]
  · intro x v
    obtain ⟨x,rfl⟩ := P.surjective x
    obtain ⟨v,rfl⟩ := Q.surjective v
    change Z (action R (P x) (Q v)) = action R (P.symm (P x)) (Q.symm (Q v))
    rw [P.symm_apply_apply,Q.symm_apply_apply,action_apply,hl,hw,action_apply,map_add,map_smul,hz,hs]

theorem parentScore_eq (hd : Module.finrank F (solveSpace s) = 3)
    (P : parent s) (Q : First 2) (Z : First 3)
    (hl : ∀ x, R.l (P.val x) = R.l x) (hw : ∀ x, R.w (P.val x) = Q (R.w x))
    (hz : ∀ v w, Z (product (Q v) (Q w)) = product v w)
    {ps : Places} {rs ss ts zs : List ℕ} {bs : List (List ℕ)}
    (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) (hs : SolutionColumns (model R) ss bs)
    (ht : Encodes P.val ts) (he : Encodes Z zs) :
    parentScore 3 P = linearValue (3*m)
      (systemWords d 2 3 m ps rs ss bs (transpose d ts) zs) := by
  let g : (model R).stabilizer := ⟨_,admits R P.val Q Z hl hw hz⟩
  have hP : (g⁻¹).val.1 = P.val := inv_inv P.val
  rw [score_unique R hd,← hP,score_eq,← Datum.fixed_pow,MulAction.fixedBy_inv,Datum.fixed_pow]
  exact Shared.term_eq (A := model R) R (by decide) g hp hr hs (transpose_dual ht) he

#print axioms parentScore_eq

end Three

end Gruppen2048.Binary.Third.Wide
