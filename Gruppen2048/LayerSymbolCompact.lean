module

public import Gruppen2048.LayerSymbolBucket
public import Gruppen2048.LayerSymbolFixed

/-! Der Koeffiziententest liefert die Erzeugerrelationen für jede untere Zelle. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


namespace Motion
variable (b : Motion d e) (M : Mat) (D : Deck) (t u : F2) (g : Layout d)

def compactRel (h : ℕ) : Bool := decide (
  checkEq (b.lw 0) zero = true ∧
  (∀ i j : Bits e, checkEq (b.lw (i.val ^^^ j.val))
    (add D.T (add D.T (b.lw i.val) (b.lw j.val)) (b.ww M D t u h i.val j.val)) = true) ∧
  (∀ (i : Fin d) (j : Bits e),
    checkEq (add D.T (action M D i (b.lw j.val)) (b.mixed M D t u h i j.val))
      (b.reversed M D t u h i j.val) = true) ∧
  (∀ i : Fin d, checkEq (b.xx M D t u g h i i) (b.lw (D.crossAt i i)) = true) ∧
  (∀ i j : Fin d, i ≠ j →
    let v := D.crossAt i j ^^^ D.crossAt j i
    checkEq (b.xx M D t u g h i j)
      (add D.T (add D.T (b.lw v) (b.xx M D t u g h j i)) (b.wx M D t u h v j i)) = true))

variable {n : ℕ} (B : Bank n) (a : Aff)

def compact (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && b.compactRel M B.D (atPoly B d e w) (atPoly B d e v) g h

variable {b M B a g}

set_option maxHeartbeats 1500000 in
theorem compact_ok (hg : ∀ i j, AdditiveX (g i j)) (ht : b.compact M g B a h = true) (i : Bits n) :
    B.checks g M e h (a.src i.val) i.val (b.concrete h i.val) = true := by
  have hv : applyProg i.val (varsAt 0 n) = i.val := by
    rw [eval_varsAt,Nat.shiftRight_zero,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hz,hw,hm,hq,hs⟩ := of_decide_eq_true hr
  refine Bool.and_eq_true_iff.mpr ⟨b.lift_ok M B.D i.val hl,decide_eq_true ?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := checkEq_ok i.val hz
    rw [eval_lw (h:=h),eval_zero] at hh
    exact hh
  · intro j k
    have hh := checkEq_ok i.val (hw j k)
    simp only [ww,gap,eval_add,eval_lw (h:=h),eval_minus,eval_lift,eval_bank,eval_const,
      eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k
    have hh := checkEq_ok i.val (hm j k)
    simp only [mixed,reversed,gap,eval_add,eval_action,eval_lw (h:=h),eval_minus,eval_lift,
      eval_bank,eval_const,eval_img (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j
    have hh := checkEq_ok i.val (hq j)
    simp only [xx,eval_minus,eval_lift,eval_add,eval_inc hg,eval_bank,eval_const,eval_img (h:=h),
      eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k hjk
    have hh := checkEq_ok i.val (hs j k hjk)
    simp only [xx,wx,gap,eval_minus,eval_lift,eval_add,eval_inc hg,eval_bank,eval_const,eval_mul,
      eval_img (h:=h),eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh

#print axioms compact_ok
end Motion
end Gruppen2048.Binary.Fourth.Layer.Symbol
