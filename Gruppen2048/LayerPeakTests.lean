module

public import Gruppen2048.LayerPeakShift

/-! Die simultane Prüfung impliziert alle Erzeugerrelationen. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h : ℕ}

variable (n : ℕ) (b : Motion d e) (M : Mat) (D : Deck) (t u : F2) (g : Layout d)

def gap (h : ℕ) (a c : RawWord) (p q : HWord) :=
  diff D (u p q) (lift n b M h (t (constant a) (constant c)))

def ww (h i j : ℕ) := gap n b M D t u h (W i) (W j) (constant (Shift.w M i)) (constant (Shift.w M j))

def mixed (h : ℕ) (i : Fin d) (j : ℕ) :=
  gap n b M D t u h (Fast.X i) (W j) (b.img M i) (constant (Shift.w M j))

def reversed (h : ℕ) (i : Fin d) (j : ℕ) :=
  gap n b M D t u h (W j) (Fast.X i) (constant (Shift.w M j)) (b.img M i)

def xx (h : ℕ) (i j : Fin d) :=
  diff D (u (b.img M i) (b.img M j))
    (lift n b M h (plus D.T (t (constant (Fast.X i)) (constant (Fast.X j))) (tbl n (b.inc g i j))))

def wx (h v : ℕ) (i j : Fin d) :=
  gap n b M D t u h (W v) (D.mul (Fast.X i) (Fast.X j)) (constant (Shift.w M v))
    (mul D (b.img M i) (b.img M j))

def rel (h : ℕ) : Bool := decide (
  eqP (tbl n (b.lw 0)) zero = true ∧
  (∀ i j : Bits e, eqP (tbl n (b.lw (i.val ^^^ j.val)))
    (plus D.T (plus D.T (tbl n (b.lw i.val)) (tbl n (b.lw j.val))) (ww n b M D t u h i.val j.val)) = true) ∧
  (∀ (i : Fin d) (j : Bits e),
    eqP (plus D.T (tbl n (Motion.action M D i (b.lw j.val))) (mixed n b M D t u h i j.val))
      (reversed n b M D t u h i j.val) = true) ∧
  (∀ i : Fin d, eqP (xx n b M D t u g h i i) (tbl n (b.lw (D.crossAt i i))) = true) ∧
  (∀ i j : Fin d, i ≠ j →
    let v := D.crossAt i j ^^^ D.crossAt j i
    eqP (xx n b M D t u g h i j)
      (plus D.T (plus D.T (tbl n (b.lw v)) (xx n b M D t u g h j i)) (wx n b M D t u h v j i)) = true))

variable {n : ℕ} (B : Bank n) (a : Aff)

def check (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && rel n b M B.D (shortAt B d e (table n w)) (shortAt B d e (table n v)) g h

variable {b M B a g}

set_option maxHeartbeats 1500000 in
theorem check_ok (hg : ∀ i j, AdditiveX (g i j)) (ht : Peak.check b M g B a h = true) (i : Bits n) :
    B.checks g M e h (a.src i.val) i.val (b.concrete h i.val) = true := by
  have hv : applyProg i.val (varsAt 0 n) = i.val := by
    rw [eval_varsAt,Nat.shiftRight_zero,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hz,hw,hm,hq,hs⟩ := of_decide_eq_true hr
  refine Bool.and_eq_true_iff.mpr ⟨b.lift_ok M B.D i.val hl,decide_eq_true ?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := eqP_ok i.val hz
    rw [at_tbl i.val i.isLt,Motion.eval_lw (h:=h)] at hh
    exact hh
  · intro j k
    have hh := eqP_ok i.val (hw j k)
    simp only [at_tbl i.val i.isLt,ww,gap,at_plus,Motion.eval_lw (h:=h),at_diff,at_lift i.isLt,at_short i.isLt,table_ok i.isLt,eval_const,
      eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k
    have hh := eqP_ok i.val (hm j k)
    simp only [at_tbl i.val i.isLt,mixed,reversed,gap,at_plus,Motion.eval_action,Motion.eval_lw (h:=h),at_diff,at_lift i.isLt,
      at_short i.isLt,table_ok i.isLt,eval_const,Motion.eval_img (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j
    have hh := eqP_ok i.val (hq j)
    simp only [at_tbl i.val i.isLt,xx,at_diff,at_lift i.isLt,at_plus,Motion.eval_inc hg,at_short i.isLt,table_ok i.isLt,eval_const,Motion.eval_img (h:=h),
      Motion.eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k hjk
    have hh := eqP_ok i.val (hs j k hjk)
    simp only [at_tbl i.val i.isLt,xx,wx,gap,at_diff,at_lift i.isLt,at_plus,Motion.eval_inc hg,at_short i.isLt,table_ok i.isLt,eval_const,eval_mul,
      Motion.eval_img (h:=h),Motion.eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh

#print axioms check_ok
end Gruppen2048.Binary.Fourth.Layer.Peak
