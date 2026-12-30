module

public import Gruppen2048.LayerRootRowSwitchSample

/-! Substitute the columns of a linear map in every product of two forms. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Third.Wide Switch Switch.Products Eval

variable {m n : ℕ}

theorem dot_matrix (cs : List ℕ) (u : ℕ) (x : Vec n) :
    dot u (matrix m n cs x) = dot (runCols (transpose m cs) u) x := by
  have ht : (transpose m cs).length = m := by simp [transpose]
  have hi (i : Fin m) : (transpose m cs)[i.val]! = row cs i.val := by
    have hh : i.val < (List.range m).length := by simp
    rw [transpose,map_bang _ hh,show (List.range m)[i.val]! = i.val by simp]
  unfold dot
  rw [run_eq,unpack_applyBits ht]
  simp only [linear,dot,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hi,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ac_rfl

def Formula.pull (cs : List ℕ) (q : Formula) : Formula :=
  ⟨runCols cs q.linear,q.terms.map fun t => (runCols cs t.1,runCols cs t.2)⟩

theorem Formula.pull_output (cs : List ℕ) (q : Formula) (x : Vec n) :
    (q.pull (transpose m cs)).output x = q.output (matrix m n cs x) := by
  rw [output,output,pull,dot_matrix]
  congr 1
  induction q.terms with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,Products.value,Products.value,ih,dot_matrix,dot_matrix]

def agrees (a b : Work) (cs : List ℕ) :=
  let tr := transpose a.system.cols.length cs
  a.system.extra.isNone && b.system.extra.isNone &&
    (a.system.scale == b.system.scale) && (a.system.b == b.system.b) &&
    (a.system.width == b.system.width) && consistent (a.top.map (Formula.pull tr)) b.system

theorem pull_solve {a b : Work} {cs : List ℕ} (ha : a.ok = true)
    (hb : b.ok = true) (h : agrees a b cs = true) (x : Vec b.system.cols.length) :
    solve b.top b.system x ↔
      solve a.top a.system (matrix a.system.cols.length b.system.cols.length cs x) := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨hna,hnb⟩,_⟩,he⟩,hw⟩,ht⟩ := h
  have hn : a.top.length = a.system.width :=
    eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).2).1
  have heq := (algebra (Bool.and_eq_true_iff.mp hb).2 x).trans (algebra ht x).symm
  rw [heq]
  simp only [solve,hna,hnb,he,not_false_eq_true,and_true]
  rw [hw]
  have hlen : a.top.length = b.system.width := hn.trans hw
  refine forall_congr' fun i => ?_
  rw [map_bang _ (i.isLt.trans_eq hlen.symm),Formula.pull_output]

#print axioms dot_matrix
#print axioms Formula.pull_output
#print axioms pull_solve

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
