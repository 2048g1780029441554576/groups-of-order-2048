module

public import Gruppen2048.LayerPeakGate
public import Gruppen2048.LayerThinTravel

/-! Jede Zelle erhält 16 Plätze für Erzeugerpaare. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak.Batch
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h x : ℕ}


abbrev Slot := Fin 16
def addr (x : ℕ) (r : Slot) := 16*x + r.val

theorem limit (hx : x < 2^n) (r : Slot) : addr x r < 2^(n+4) := by
  rw [pow_add]
  unfold addr
  omega

def rep : ℕ → ℕ → ℕ
 | 0,m => m
 | t+1,m =>
    let w := rep t m &&& ones (t+4)
    w ||| (w <<< (2^(t+4)))

theorem rep_bit (hx : x < 2^n) (r : Slot) (m : ℕ) :
    (rep n m).testBit (addr x r) = m.testBit r.val := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this,rep,addr]
  | succ t ih =>
    rw [pow_succ] at hx
    rw [rep]
    by_cases h : x < 2^t
    · have h' := limit h r
      simp only [Nat.testBit_or,Nat.testBit_land,Nat.testBit_shiftLeft,decide_eq_false (not_le.mpr h'),
        Bool.false_and,Bool.or_false,oneBit h',Bool.and_true,ih h]
    · have h' : addr x r ≥ 2^(t+4) := by unfold addr; rw [pow_add]; omega
      have hh : addr x r - 2^(t+4) = addr (x-2^t) r := by unfold addr; rw [pow_add]; omega
      have ht : x - 2^t < 2^t := by omega
      have hu : (ones (t+4)).testBit (addr x r) = false := by simp [ones,Nat.testBit_two_pow_sub_one,h']
      simp only [Nat.testBit_or,Nat.testBit_land,Nat.testBit_shiftLeft,decide_eq_true h',
        hu,Bool.and_false,Bool.false_or,Bool.true_and,hh,oneBit (limit ht r),Bool.and_true,ih ht]

structure Index (k : ℕ) where
  pos : Slot → Fin k
  mask : Fin k → ℕ
  ok : ∀ (r : Slot) (j : Fin k), (mask j).testBit r.val = true ↔ pos r = j

def fan : {k : ℕ} → (Fin k → ℕ) → (Fin k → Program) → Program
  | 0,_,_ => []
  | _+1,s,f => slice (s 0) (f 0) ++ fan (Fin.tail s) (Fin.tail f)

theorem fan_zero {k y : ℕ} (s : Fin k → ℕ) (f : Fin k → Program)
    (hs : ∀ i, (s i).testBit y ≠ true) : val y (fan s f) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fan,val_cat,val_slice,if_neg (hs 0),ih (Fin.tail s) (Fin.tail f) (fun i => hs i.succ),Nat.zero_xor]

theorem fan_val {k y : ℕ} (s : Fin k → ℕ) (f : Fin k → Program) (i : Fin k)
    (hs : ∀ j, (s j).testBit y = true ↔ i = j) : val y (fan s f) = val y (f i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [fan,val_cat,val_slice]
    cases i using Fin.cases with
    | zero =>
      rw [if_pos ((hs 0).mpr rfl),fan_zero (Fin.tail s) (Fin.tail f) (fun j => mt (hs j.succ).mp (Fin.succ_ne_zero _).symm),Nat.xor_zero]
    | succ i =>
      rw [if_neg (mt (hs 0).mp (Fin.succ_ne_zero _)),Nat.zero_xor]
      exact ih _ _ i (fun j => (hs j.succ).trans Fin.succ_inj)

variable {k : ℕ}
def select (n : ℕ) (a : Index k) (v : Fin k → Program) :=
  fan (fun i => rep n (a.mask i)) v

theorem val_sel (hx : x < 2^n) (r : Slot) (a : Index k) (v : Fin k → Program) :
    val (addr x r) (select n a v) = val (addr x r) (v (a.pos r)) :=
  fan_val _ _ _ (by intro j; rw [rep_bit hx]; exact a.ok r j)

def sel (n : ℕ) (a : Index k) (f : Fin k → PairCode) :=
  (select n a (fun i => (f i).1),select n a (fun i => (f i).2))

theorem at_sel (hx : x < 2^n) (r : Slot) (a : Index k) (f : Fin k → PairCode) :
    atX (addr x r) (sel n a f) = atX (addr x r) (f (a.pos r)) :=
  Prod.ext (val_sel hx r a _) (val_sel hx r a _)

def tab (n : ℕ) := expand (n+4) (fun i => stripe (4+i) (n+4))
def duo (n : ℕ) (p : PairCode) : PairCode := (tab n p.1,tab n p.2)

theorem val_tab (hx : x < 2^n) (r : Slot) (p : Program) :
    val (addr x r) (tab n p) = applyProg x p := by
  apply expand_ok (limit hx r)
  intro i
  have ht : addr x r >>> 4 = x := by rw [Nat.shiftRight_eq_div_pow]; unfold addr; omega
  rw [stripeBit _ (limit hx r),← Nat.testBit_shiftRight,ht]

theorem at_duo (hx : x < 2^n) (r : Slot) (p : PairCode) :
    atX (addr x r) (duo n p) = Symbol.read x p :=
  Prod.ext (val_tab hx r _) (val_tab hx r _)
#print axioms at_sel
#print axioms at_duo
def ai0 : Index 8 where
  pos r := ⟨1 + r.val % 2,by revert r; decide +kernel⟩
  mask := ![0,21845,43690,0,0,0,0,0]
  ok := by decide +kernel

def ai1 : Index 8 where
  pos r := ⟨4,by revert r; decide +kernel⟩
  mask := ![0,0,0,0,65535,0,0,0]
  ok := by decide +kernel

def aj : Index 8 where
  pos r := ⟨r.val / 2,by revert r; decide +kernel⟩
  mask := ![3,12,48,192,768,3072,12288,49152]
  ok := by decide +kernel

def ax0 : Index 8 where
  pos r := ⟨(1 + r.val % 2) ^^^ (r.val / 2),by revert r; decide +kernel⟩
  mask := ![36,129,66,24,9216,33024,16896,6144]
  ok := by decide +kernel

def ax1 : Index 8 where
  pos r := ⟨4 ^^^ (r.val / 2),by revert r; decide +kernel⟩
  mask := ![768,3072,12288,49152,3,12,48,192]
  ok := by decide +kernel

def bj : Index 8 where
  pos r := ⟨![1,2,4,4] (⟨r.val / 4,by omega⟩ : Fin 4),by revert r; decide +kernel⟩
  mask := ![0,15,240,0,65280,0,0,0]
  ok := by decide +kernel

def di : Index 4 where
  pos r := ⟨r.val % 4,by revert r; decide +kernel⟩
  mask := ![4369,8738,17476,34952]
  ok := by decide +kernel

def dj : Index 4 where
  pos r := ⟨r.val / 4,by revert r; decide +kernel⟩
  mask := ![15,240,3840,61440]
  ok := by decide +kernel

def ij : Index 16 where
  pos r := ⟨r.val % 4 * 4 + r.val / 4,by revert r; decide +kernel⟩
  mask := ![1,16,256,4096,2,32,512,8192,4,64,1024,16384,8,128,2048,32768]
  ok := by decide +kernel

def ai (z : Bool) := if z then ai1 else ai0
def ax (z : Bool) := if z then ax1 else ax0
theorem diffs : ∀ (z : Bool) (r : Slot), ((ax z).pos r).val =
    ((ai z).pos r).val ^^^ (aj.pos r).val := by decide +kernel


def corr (n h : ℕ) (p : Program) : Extra → Program
  | [] => []
  | (a,q)::l =>
    slice (mon (ones (n+4)) (fun i => if i < h then plane i p else 0) a a) (tab n q) ++ corr n h p l

theorem corr_ok {x : ℕ} (hx : x < 2^n) (r : Slot) (h : ℕ) (p : Program) (l : Extra) :
    val (addr x r) (corr n h p l) = applyProg (val (addr x r) p % 2^h) (Symbol.coeff x l) := by
  have hv : ∀ i, (if i < h then plane i p else 0).testBit (addr x r) = (val (addr x r) p % 2^h).testBit i := by
    intro i
    by_cases hi : i < h <;> simp [hi,Nat.testBit_mod_two_pow]
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [corr,val_cat,val_slice,val_tab hx r,ih]
    simp only [Symbol.coeff,List.map_cons,applyProg,mon_ok (oneBit (limit hx r)) hv _ _ le_rfl]

def lift (n : ℕ) (b : Motion d e) (M : Mat) (h : ℕ) (p : PairCode) : PairCode :=
  (lmap (applyBits M.Z) p.1,lmap (applyBits M.U) p.2 ++ corr n h p.1 b.u)

theorem at_lift {x : ℕ} (hx : x < 2^n) (r : Slot) (b : Motion d e) (M : Mat) (h : ℕ) (p : PairCode) :
    atX (addr x r) (lift n b M h p) = (b.concrete h x).lift M h (atX (addr x r) p) := by
  have hz := b.eval_correction x h (lit (val (addr x r) p.1))
  rw [Motion.correction,eval_inject,eval_bounded,eval_lit] at hz
  simp only [atX,lift,Shift.lift,val_bits,val_cat,corr_ok hx r,hz]


def pairBits (n : ℕ) (u v : ℕ → ℕ) (i : ℕ) := if i < n then u i else v (i-n)
theorem pair_ok {a b : ℕ} {u v : ℕ → ℕ} (hu : ∀ i, (u i).testBit x = a.testBit i)
    (hv : ∀ i, (v i).testBit x = b.testBit i) (n i : ℕ) :
    (pairBits n u v i).testBit x = (catBits n a b).testBit i := by
  by_cases hi : i < n
  · rw [pairBits,if_pos hi,hu,catBits_low _ _ hi]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [pairBits,if_neg hi,Nat.add_sub_cancel_left,hv,catBits_high]

def inBits (d : ℕ) (p : PairCode) :=
  pairBits d (fun i => plane i p.2) (fun i => plane i p.1)

def run2 (n d e : ℕ) (p q c : PairCode) : PairCode :=
  let v := pairBits (d+e) (inBits d p) (inBits d q)
  (expand n v c.1, expand n v c.2)

section
variable (hx : x < 2^n)

include hx in
theorem run2_ok (d e : ℕ) (p q c : PairCode) :
    atX x (run2 n d e p q c) = runCode d e c (atX x p) (atX x q) := by
  have hh (t : PairCode) : ∀ i, (inBits d t i).testBit x =
      (catBits d (val x t.2) (val x t.1)).testBit i :=
    pair_ok (fun i => plane_ok x i t.2) (fun i => plane_ok x i t.1) d
  have hc := pair_ok (hh p) (hh q) (d+e)
  exact Prod.ext (expand_ok hx hc _) (expand_ok hx hc _)

def gather (n d e : ℕ) (T : List ℕ) (p q : PairCode) (v : Program) :
    {l : ℕ} → (Fin l → PairCode) → ℕ → PairCode
  | 0, _, _ => ([],[])
  | _+1, f, i =>
    plus T (pick (plane i v) (run2 n d e p q (f 0))) (gather n d e T p q v (Fin.tail f) (i+1))

include hx in
theorem at_gather {l : ℕ} (d e : ℕ) (T : List ℕ) (p q : PairCode)
    (v : Program) (f : Fin l → PairCode) (i : ℕ) :
    atX x (gather n d e T p q v f i) =
      Fast.total d e T (atX x p) (atX x q) f (val x v >>> i) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [gather,at_plus,at_pick,plane_ok,run2_ok hx,ih]
    conv => rhs; rw [Fast.total]
    simp only [Nat.testBit_shiftRight,Nat.add_zero,← Nat.shiftRight_add]
    cases hv : (val x v).testBit i <;> simp [cadd,(bits_add T).zero]


def bothAt {m : ℕ} (B : Bank m) (n d e : ℕ) (v : Program) (p q : PairCode) : PairCode :=
  plus B.D.T (run2 n d e p q B.base) (gather n d e B.D.T p q v B.col 0)

include hx in
theorem at_both {m : ℕ} (B : Bank m) (d e : ℕ) (v : Program) (p q : PairCode) :
    atX x (bothAt B n d e v p q) = B.atWord d e (val x v) (atX x p) (atX x q) := by
  rw [bothAt,at_plus,run2_ok hx,at_gather hx,Nat.shiftRight_zero]
  rfl

#print axioms at_both
#print axioms Batch.at_lift



end

def left (a : Fin 16) : Fin 4 := ⟨a.val / 4,by omega⟩
def right (a : Fin 16) : Fin 4 := ⟨a.val % 4,by omega⟩
theorem left_ij : ∀ r, left (ij.pos r) = di.pos r := by decide +kernel
theorem right_ij : ∀ r, right (ij.pos r) = dj.pos r := by decide +kernel

theorem covers : ∀ (i : Fin 3) (j : Bits 3), ∃ z : Bool, ∃ r : Slot,
    ((ai z).pos r).val = 2^i.val ∧ aj.pos r = j := by decide +kernel
theorem coversM : ∀ (i : Fin 4) (j : Fin 3), ∃ r : Slot,
    di.pos r = i ∧ (bj.pos r).val = 2^j.val := by decide +kernel
theorem coversX : ∀ i j : Fin 4, ∃ r : Slot, di.pos r = i ∧ dj.pos r = j := by
  decide +kernel

def hw (n : ℕ) (p : HWord) := duo n (p.1,lit p.2)
theorem at_hw (hx : x < 2^n) (r : Slot) (p : HWord) :
    atX (addr x r) (hw n p) = Symbol.readW x p := by
  rw [hw,at_duo hx r]; simp [Symbol.read,Symbol.readW]
def fixed (n : ℕ) (p : RawWord) := hw n (constant p)
theorem at_fixed (hx : x < 2^n) (r : Slot) (p : RawWord) :
    atX (addr x r) (fixed n p) = p := by rw [fixed,at_hw hx,eval_const]

theorem cut (B : Bank n) (u : ℕ) (p q : RawWord) (m : ℕ)
    (h : clearMask 4 3 p.2 q.2 &&& m = m) :
    (B.trim m).atWord 4 3 u p q = B.atWord 4 3 u p q := by
  have hc : arg 4 3 p q &&& m = 0 := by
    conv => lhs; rhs; rw [← h]
    rw [← Nat.and_assoc,arg_clear,Nat.zero_and]
  exact congrArg₂ (cadd B.D.T) (trim_run hc B.base) (trim_total hc B.D.T B.col u)
theorem cutL (B : Bank n) (u v : ℕ) (q : RawWord) :
    (B.trim 15).atWord 4 3 u (v,0) q = B.atWord 4 3 u (v,0) q := by
  apply cut; by_cases h : q.2 = 0 <;> simp only [clearMask,if_pos rfl,h,ite_false,ite_true] <;> decide +kernel
theorem cutR (B : Bank n) (u : ℕ) (p : RawWord) (v : ℕ) :
    (B.trim 1920).atWord 4 3 u p (v,0) = B.atWord 4 3 u p (v,0) := by
  apply cut; by_cases h : p.2 = 0 <;> simp only [clearMask,if_pos rfl,h,ite_false,ite_true] <;> decide +kernel
theorem cutW (B : Bank n) (u v w : ℕ) :
    (B.trim 1935).atWord 4 3 u (v,0) (w,0) = B.atWord 4 3 u (v,0) (w,0) := by
  apply cut
  change clearMask 4 3 0 0 &&& 1935 = 1935
  decide +kernel

#print axioms cutL
end Gruppen2048.Binary.Fourth.Layer.Peak.Batch
