module

public import Gruppen2048.LayerSymbolShift
public import Gruppen2048.LayerSymbolFixed

/-! Der Koeffiziententest liefert die Erzeugerrelationen für jede untere Zelle. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


namespace Motion
variable (b : Motion d e) (M : Mat) (D : Deck) (t u : F2) (g : Layout d)

def gap (h : ℕ) (a c : RawWord) (p q : HWord) :=
  minus D (u p q) (b.lift M h (t (constant a) (constant c)))

def ww (h i j : ℕ) := b.gap M D t u h (W i) (W j) (constant (Shift.w M i)) (constant (Shift.w M j))

def mixed (h : ℕ) (i : Fin d) (j : ℕ) :=
  b.gap M D t u h (Fast.X i) (W j) (b.img M i) (constant (Shift.w M j))

def reversed (h : ℕ) (i : Fin d) (j : ℕ) :=
  b.gap M D t u h (W j) (Fast.X i) (constant (Shift.w M j)) (b.img M i)

def inc (i j : Fin d) : PairCode := ([],if i ≤ j then lmap (g i j) b.q else [])

def xx (h : ℕ) (i j : Fin d) :=
  minus D (u (b.img M i) (b.img M j))
    (b.lift M h (add D.T (t (constant (Fast.X i)) (constant (Fast.X j))) (b.inc g i j)))

def wx (h v : ℕ) (i j : Fin d) :=
  b.gap M D t u h (W v) (D.mul (Fast.X i) (Fast.X j)) (constant (Shift.w M v))
    (mul D (b.img M i) (b.img M j))

def rel (h : ℕ) : Bool := decide (
  same2 (b.lw 0) zero = true ∧
  (∀ i j : Bits e, same2 (b.lw (i.val ^^^ j.val))
    (add D.T (add D.T (b.lw i.val) (b.lw j.val)) (b.ww M D t u h i.val j.val)) = true) ∧
  (∀ (i : Fin d) (j : Bits e),
    same2 (add D.T (action M D i (b.lw j.val)) (b.mixed M D t u h i j.val))
      (b.reversed M D t u h i j.val) = true) ∧
  (∀ i : Fin d, same2 (b.xx M D t u g h i i) (b.lw (D.crossAt i i)) = true) ∧
  (∀ i j : Fin d, i ≠ j →
    let v := D.crossAt i j ^^^ D.crossAt j i
    same2 (b.xx M D t u g h i j)
      (add D.T (add D.T (b.lw v) (b.xx M D t u g h j i)) (b.wx M D t u h v j i)) = true))

variable {n : ℕ} (B : Bank n) (a : Aff)

def check (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && b.rel M B.D (atPoly B d e w) (atPoly B d e v) g h

variable {b M B a g}

theorem eval_inc (hg : ∀ i j, AdditiveX (g i j)) (x : ℕ) (i j : Fin d) :
    read x (b.inc g i j) = (0,if i ≤ j then g i j (applyProg x b.q) else 0) := by
  by_cases he : i ≤ j
  · simp only [inc,read,if_pos he,eval_map x (hg i j),applyProg]
  · simp only [inc,read,if_neg he,applyProg]

set_option maxHeartbeats 1500000 in
theorem check_ok (hg : ∀ i j, AdditiveX (g i j)) (ht : b.check M g B a h = true) (i : Bits n) :
    B.checks g M e h (a.src i.val) i.val (b.concrete h i.val) = true := by
  have hv : applyProg i.val (varsAt 0 n) = i.val := by
    rw [eval_varsAt,Nat.shiftRight_zero,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hz,hw,hm,hq,hs⟩ := of_decide_eq_true hr
  refine Bool.and_eq_true_iff.mpr ⟨b.lift_ok M B.D i.val hl,decide_eq_true ?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := same2_ok i.val hz
    rw [eval_lw (h:=h),eval_zero] at hh
    exact hh
  · intro j k
    have hh := same2_ok i.val (hw j k)
    simp only [ww,gap,eval_add,eval_lw (h:=h),eval_minus,eval_lift,eval_bank,eval_const,
      eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k
    have hh := same2_ok i.val (hm j k)
    simp only [mixed,reversed,gap,eval_add,eval_action,eval_lw (h:=h),eval_minus,eval_lift,
      eval_bank,eval_const,eval_img (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j
    have hh := same2_ok i.val (hq j)
    simp only [xx,eval_minus,eval_lift,eval_add,eval_inc hg,eval_bank,eval_const,eval_img (h:=h),
      eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k hjk
    have hh := same2_ok i.val (hs j k hjk)
    simp only [xx,wx,gap,eval_minus,eval_lift,eval_add,eval_inc hg,eval_bank,eval_const,eval_mul,
      eval_img (h:=h),eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh

#print axioms check_ok
end Motion
end Gruppen2048.Binary.Fourth.Layer.Symbol
