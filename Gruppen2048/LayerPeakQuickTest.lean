module

public import Gruppen2048.LayerPeakQuick

/-! 16 Plätze mit der geordneten Relationsprüfung. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak.Batch.Quick
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h x : ℕ}




def diag : ℕ := 33825
def off : ℕ := 31710
theorem squares : ∀ r, diag.testBit r.val = true ↔ di.pos r = dj.pos r := by decide +kernel
theorem swaps : ∀ r, off.testBit r.val = true ↔ di.pos r ≠ dj.pos r := by decide +kernel

def on (n m : ℕ) (p q : PairCode) := eqP (pick (rep n m) p) (pick (rep n m) q)

theorem at_on (hx : x < 2^n) {m : ℕ} {p q : PairCode} {r : Slot}
    (hm : m.testBit r.val = true) (h : on n m p q = true) :
    atX (addr x r) p = atX (addr x r) q := by
  have hh := eqP_ok (addr x r) h
  rwa [at_pick,at_pick,rep_bit hx,if_pos hm,if_pos hm] at hh

def applyAct (M : Mat) (D : Deck) (i : Fin 4) (p : PairCode) : PairCode :=
  ([],lmap (bil2 D.C M.P[i.val]!) p.1)

theorem at_act (x : ℕ) (M : Mat) (D : Deck) (i : Fin 4) (p : PairCode) :
    atX x (applyAct M D i p) = Shift.act M D i (atX x p) :=
  Prod.ext rfl (val_map x (bil_add _ _) _)

variable (b : Motion 4 3) (M : Mat) (g : Layout 4) (B : Bank n) (a : Aff)

def source (n : ℕ) (a : Aff) := tab n (lit a.base ++ lmap (applyBits a.cols) (varsAt 0 n))
def dest (n : ℕ) := tab n (varsAt 0 n)

def vs (n : ℕ) (i : Index 8) := sel n i fun j => fixed n (W j.val)
def ms (n : ℕ) (i : Index 8) (M : Mat) := sel n i fun j => fixed n (Shift.w M j.val)
def ls (n : ℕ) (i : Index 8) (b : Motion 4 3) := sel n i fun j => duo n (b.lw j.val)
def xs (n : ℕ) (i : Index 4) := sel n i fun j => fixed n (Fast.X j)
def ys (n : ℕ) (i : Index 4) (b : Motion 4 3) (M : Mat) := sel n i fun j => hw n (b.img M j)
def delta (n : ℕ) (b : Motion 4 3) (M : Mat) (D : Deck) (h : ℕ) (p q : PairCode) :=
  diff D q (lift n b M h p)

def ww (h : ℕ) (z : Bool) :=
  let f := bothQ (B.trim 1935) (n+4) 4 3
  let p := f (source n a) (vs n (ai z)) (vs n aj)
  let q := f (dest n) (ms n (ai z) M) (ms n aj M)
  eqP (ls n (ax z) b) (plus B.D.T (plus B.D.T (ls n (ai z) b) (ls n aj b)) (delta n b M B.D h p q))

def mix (h : ℕ) :=
  let f := bothQ (B.trim 1920) (n+4) 4 3
  let z := bothQ (B.trim 15) (n+4) 4 3
  let p := delta n b M B.D h (f (source n a) (xs n di) (vs n bj)) (f (dest n) (ys n di b M) (ms n bj M))
  let q := delta n b M B.D h (z (source n a) (vs n bj) (xs n di)) (z (dest n) (ms n bj M) (ys n di b M))
  eqP (plus B.D.T (sel n di (fun i => applyAct M B.D i (ls n bj b))) p) q

def xx (h : ℕ) (i j : Index 4) (u v : Fin 16 → Fin 4) :=
  let f := bothQ B (n+4) 4 3
  let p := f (source n a) (xs n i) (xs n j)
  let q := f (dest n) (ys n i b M) (ys n j b M)
  delta n b M B.D h (plus B.D.T p (sel n ij fun t => duo n (b.inc g (u t) (v t)))) q

def crs (D : Deck) (t : Fin 16) := D.crossAt (left t) (right t) ^^^ D.crossAt (right t) (left t)

def wx (h : ℕ) :=
  let f := bothQ (B.trim 15) (n+4) 4 3
  let p := f (source n a) (sel n ij fun t => fixed n (W (crs B.D t)))
    (sel n ij fun t => fixed n (B.D.mul (Fast.X (right t)) (Fast.X (left t))))
  let q := f (dest n) (sel n ij fun t => fixed n (Shift.w M (crs B.D t)))
    (sel n ij fun t => hw n (Symbol.mul B.D (b.img M (right t)) (b.img M (left t))))
  delta n b M B.D h p q

def rel (h : ℕ) : Bool := decide (
  eqP (duo n (b.lw 0)) zero = true ∧
  (∀ z, ww b M B a h z = true) ∧ mix b M B a h = true ∧
  on n diag (xx b M g B a h di dj left right)
    (sel n di fun i => duo n (b.lw (B.D.crossAt i i))) = true ∧
  on n off (xx b M g B a h di dj left right)
    (plus B.D.T (plus B.D.T (sel n ij fun t => duo n (b.lw (crs B.D t)))
      (xx b M g B a h dj di right left)) (wx b M B a h)) = true)

def check (h : ℕ) := b.checkLift M B.D h && rel b M g B a h

theorem val_src (hx : x < 2^n) (r : Slot) (a : Aff) :
    val (addr x r) (source n a) = a.src x := by
  rw [source,val_tab hx,eval_append,eval_lit,eval_bits,eval_varsAt,Nat.shiftRight_zero,Nat.mod_eq_of_lt hx]
  rfl
theorem val_dest (hx : x < 2^n) (r : Slot) : val (addr x r) (dest n) = x := by
  rw [dest,val_tab hx,eval_varsAt,Nat.shiftRight_zero,Nat.mod_eq_of_lt hx]

#print axioms at_on
variable {b : Motion 4 3} {M : Mat} {g : Layout 4} {B : Bank n} {a : Aff}

set_option maxHeartbeats 2600000 in
theorem check_ok (hg : ∀ i j, AdditiveX (g i j)) (ht : Quick.check b M g B a h = true) (x : Bits n) :
    B.thinChecks g M 3 h (a.src x.val) x.val (b.concrete h x.val) = true := by
  have hx := x.isLt
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hz,hw,hm,hq,hs⟩ := of_decide_eq_true hr
  refine Bool.and_eq_true_iff.mpr ⟨b.lift_ok M B.D x.val hl,decide_eq_true ?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := eqP_ok (addr x.val 0) hz
    rw [at_duo hx,Motion.eval_lw (h:=h)] at hh
    exact hh
  · intro i j
    obtain ⟨z,r,h1,h2⟩ := covers i j
    have hh := eqP_ok (addr x.val r) (hw z)
    simp only [ww,ls,delta,vs,ms,at_diff,Batch.at_lift hx r,at_plus,at_bothQ (limit hx r),
      val_src hx,val_dest hx,at_sel hx,at_duo hx,at_fixed hx,at_hw hx,Motion.eval_lw (h:=h),
      Shift.w,W,cutW,diffs,h1,h2] at hh
    exact hh
  · intro i j
    obtain ⟨r,h1,h2⟩ := coversM i j
    have hh := eqP_ok (addr x.val r) hm
    simp only [mix,ls,delta,vs,ms,xs,ys,at_act,at_diff,Batch.at_lift hx r,at_plus,at_bothQ (limit hx r),
      val_src hx,val_dest hx,at_sel hx,at_duo hx,at_fixed hx,at_hw hx,Motion.eval_lw (h:=h),
      Motion.eval_img (h:=h),Shift.w,W,cutL,cutR,h1,h2] at hh
    exact hh
  · intro i
    obtain ⟨r,h1,h2⟩ := coversX i i
    have hh := at_on hx ((squares r).mpr (h1.trans h2.symm)) hq
    simp only [xx,delta,xs,ys,left_ij,right_ij,Motion.eval_inc hg,at_diff,Batch.at_lift hx r,at_plus,at_bothQ (limit hx r),
      val_src hx,val_dest hx,at_sel hx,at_duo hx,at_fixed hx,at_hw hx,Motion.eval_lw (h:=h),
      Motion.eval_img (h:=h),h1,h2] at hh
    exact hh
  · intro i j he
    obtain ⟨r,h1,h2⟩ := coversX i j
    have hh := at_on hx ((swaps r).mpr (by rw [h1,h2]; exact ne_of_lt he)) hs
    simp only [xx,wx,crs,delta,xs,ys,left_ij,right_ij,Motion.eval_inc hg,eval_mul,at_diff,Batch.at_lift hx r,at_plus,at_bothQ (limit hx r),
      val_src hx,val_dest hx,at_sel hx,at_duo hx,at_fixed hx,at_hw hx,Motion.eval_lw (h:=h),
      Motion.eval_img (h:=h),Shift.w,W,cutL,h1,h2] at hh
    exact hh

#print axioms Quick.check_ok
end Gruppen2048.Binary.Fourth.Layer.Peak.Batch.Quick


