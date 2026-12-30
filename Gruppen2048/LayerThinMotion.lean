module

public import Gruppen2048.LayerThinTravel
public import Gruppen2048.LayerRootRowCached
public import Gruppen2048.LayerSymbolFixed

/-! Symbolic verification of the ordered relations, restricted to reachable terms. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


namespace Motion
variable (b : Motion d e) (M : Mat) (D : Deck) (t u : F2) (g : Layout d)

def thinRel (h : ℕ) : Bool := decide (
  same2 (b.lw 0) zero = true ∧
  (∀ (i : Fin e) (j : Bits e), same2 (b.lw ((2^i.val) ^^^ j.val))
    (add D.T (add D.T (b.lw (2^i.val)) (b.lw j.val)) (b.ww M D t u h (2^i.val) j.val)) = true) ∧
  (∀ (i : Fin d) (j : Fin e),
    same2 (add D.T (action M D i (b.lw (2^j.val))) (b.mixed M D t u h i (2^j.val)))
      (b.reversed M D t u h i (2^j.val)) = true) ∧
  (∀ i : Fin d, same2 (b.xx M D t u g h i i) (b.lw (D.crossAt i i)) = true) ∧
  (∀ i j : Fin d, i < j →
    let v := D.crossAt i j ^^^ D.crossAt j i
    same2 (b.xx M D t u g h i j)
      (add D.T (add D.T (b.lw v) (b.xx M D t u g h j i)) (b.wx M D t u h v j i)) = true))

variable {n : ℕ} (B : Bank n) (a : Aff)

def thin (E : Excerpt n) (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && b.thinRel M B.D (atExcerpt B E d e w) (atExcerpt B E d e v) g h

variable {b M B a g}

set_option maxHeartbeats 1500000 in
theorem thin_ok (hg : ∀ i j, AdditiveX (g i j))
    {E : Excerpt n} (valid : E.Valid B d e) (ht : b.thin M g B a E h = true) (i : Bits n) :
    B.thinChecks g M e h (a.src i.val) i.val (b.concrete h i.val) = true := by
  have hv : applyProg i.val (varsAt 0 n) = i.val := by
    rw [eval_varsAt,Nat.shiftRight_zero,Nat.mod_eq_of_lt i.isLt]
  simp only [thin,atExcerpt_eq valid] at ht
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hz,hw,hm,hq,hs⟩ := of_decide_eq_true hr
  refine Bool.and_eq_true_iff.mpr ⟨b.lift_ok M B.D i.val hl,decide_eq_true ?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := same2_ok i.val hz
    rw [eval_lw (h:=h),eval_zero] at hh
    exact hh
  · intro j k
    have hh := same2_ok i.val (hw j k)
    simp only [ww,gap,eval_add,eval_lw (h:=h),eval_minus,eval_lift,eval_clipped,eval_const,
      eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k
    have hh := same2_ok i.val (hm j k)
    simp only [mixed,reversed,gap,eval_add,eval_action,eval_lw (h:=h),eval_minus,eval_lift,
      eval_clipped,eval_const,eval_img (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j
    have hh := same2_ok i.val (hq j)
    simp only [xx,eval_minus,eval_lift,eval_add,eval_inc hg,eval_clipped,eval_const,eval_img (h:=h),
      eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k hjk
    have hh := same2_ok i.val (hs j k hjk)
    simp only [xx,wx,gap,eval_minus,eval_lift,eval_add,eval_inc hg,eval_clipped,eval_const,eval_mul,
      eval_img (h:=h),eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh

#print axioms thin_ok
end Motion
end Gruppen2048.Binary.Fourth.Layer.Symbol
