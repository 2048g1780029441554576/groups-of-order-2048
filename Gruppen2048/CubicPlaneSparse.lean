module

public import Gruppen2048.CubicPlaneEval

/-! Bei einer bewegten ersten Linearform kommen höchstens zwei zweite
Linearformen in Betracht. In der reinen Familie müssen beide eine
invariante Ebene erzeugen. In der gemischten Familie können sie nur
vertauscht werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing

variable {d m : ℕ} {P : First d} {ps : Places} {gs : List ℕ}

theorem amount_zero (l g : Covec d) (hl : pullForm P l ≠ l)
    (h1 : g ≠ pullForm P l) (h2 : g ≠ pullForm P l + l) :
    amount P l g = 0 := by
  classical
  have hn : l ≠ 0 := fun h => hl (by rw [h,pureEq_pull_zero])
  have hm : ¬ PureAdmissible P l g := by
    intro he
    rcases planeChange_cases l g _ he.2.2.2.1 with h | h | h | h
    · exact pureEq_pull_ne_zero P hn h
    · exact hl h
    · exact h1 h.symm
    · apply h2
      rw [h,add_comm l g,add_assoc,planeCycle_twice,add_zero]
  rw [amount,pure_count,ite_eq_right hm,mixed_count]
  simp [hl,Ne.symm h1]

theorem sum_two {α : Type*} [Fintype α] (f : α → ℕ) (u v : α) (h : u ≠ v)
    (hf : ∀ i, i ≠ u → i ≠ v → f i = 0) : ∑ i, f i = f u + f v := by
  classical
  have he : (∑ i ∈ ({u,v} : Finset α), f i) = ∑ i, f i := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    exact hf _ (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))
  rw [← he,Finset.sum_pair h]

def fastRow (d m : ℕ) (ps : Places) (gs : List ℕ) (l : ℕ) :=
  let v := applyBits gs l
  if v = l then row d m ps gs l
  else entry d m ps gs l v + entry d m ps gs l (v ^^^ l)

theorem fastRow_eq (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (l : Covec d) :
    fastRow d m ps gs (covecCode l) = row d m ps gs (covecCode l) := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  unfold fastRow
  rw [hg.apply]
  dsimp only
  split
  · rfl
  next h =>
    have hn : pullForm P l ≠ pullForm P l + l := by
      intro he
      have hz := add_left_cancel ((add_zero (pullForm P l)).trans he)
      exact h (by rw [← hz,pureEq_pull_zero])
    rw [← covec_add,row,codeSum,entry_eq hp hg,entry_eq hp hg]
    refine Eq.trans (sum_two (amount P l) _ _ hn (amount_zero l · (fun e => h (congrArg covecCode e)))).symm ?_
    exact Finset.sum_congr rfl fun g _ => (entry_eq hp hg l g).symm

def sparse (d m : ℕ) (ps : Places) (gs : List ℕ) :=
  ((List.range (2^d)).map (fastRow d m ps gs)).sum

theorem sparse_eq (hp : GoodPlaces d m ps) (hg : DualColumns P gs) :
    sparse d m ps gs = 6 * Intrinsic.higherSum 2 P := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  rw [← full_eq hp hg,sparse,full,codeSum,codeSum]
  exact Finset.sum_congr rfl fun l _ => fastRow_eq hp hg l

end Gruppen2048.Binary.Third.Plane
