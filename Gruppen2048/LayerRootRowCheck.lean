module

public import Gruppen2048.LayerRootRowFilter

/-! A smaller input to the same relation checker and dispatch theorem. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol.Motion

open Fast

variable {d e n h : ℕ} (b : Motion d e) (M : Mat) (g : Layout d) (B : Bank n) (a : Aff)

def clipped (B : Bank n) (d e : ℕ) (v : Program) : F2 := fun p q =>
  let m := clearMask d e p.2 q.2
  if m = 0 then mergedAt B d e v p q else mergedAt (B.trim m) d e v p q

theorem eval_clipped (x : ℕ) (B : Bank n) (v : Program) (p q : HWord) :
    read x (clipped B d e v p q) =
      B.atWord d e (applyProg x v) (readW x p) (readW x q) := by
  unfold clipped
  dsimp only
  split
  · exact eval_mergedAt x B v p q
  · rw [eval_mergedAt]
    exact B.trim_at d e _ (readW x p) (readW x q)

def shortCheck (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && b.compactRel M B.D (clipped B d e w) (clipped B d e v) g h

variable {b M B a g}

theorem checked (ht : b.shortCheck M g B a h = true) : b.check M g B a h = true := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hz,hw,hm,hq,hs⟩ := of_decide_eq_true hr
  refine Bool.and_eq_true_iff.mpr ⟨hl,decide_eq_true ?_⟩
  refine ⟨same2_complete (fun x => checkEq_ok x hz),?_,?_,?_,?_⟩
  · intro i j
    apply same2_complete
    intro x
    have hu := checkEq_ok x (hw i j)
    simp only [ww,gap,eval_add,eval_minus,eval_bank,eval_clipped,eval_lift] at hu ⊢
    exact hu
  · intro i j
    apply same2_complete
    intro x
    have hu := checkEq_ok x (hm i j)
    simp only [mixed,reversed,gap,eval_add,eval_minus,eval_bank,eval_clipped,eval_lift] at hu ⊢
    exact hu
  · intro i
    apply same2_complete
    intro x
    have hu := checkEq_ok x (hq i)
    simp only [xx,eval_minus,eval_bank,eval_clipped,eval_lift,eval_add] at hu ⊢
    exact hu
  · intro i j hij
    apply same2_complete
    intro x
    have hu := checkEq_ok x (hs i j hij)
    simp only [xx,wx,gap,eval_add,eval_minus,eval_bank,eval_clipped,eval_lift] at hu ⊢
    exact hu

#print axioms checked
end Gruppen2048.Binary.Fourth.Layer.Symbol.Motion
