module

public import Gruppen2048.LayerPeakBlockCore

/-! Leere Monome werden vor den Überträgen entfernt. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak.Batch
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h x : ℕ}

def productNZ (u : ℕ) (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => u
  | s+1,a => if a = 0 then u else
    let w := v a.log2
    if w = 0 then 0 else w &&& productNZ u v s (a - 2^a.log2)

theorem product_eq (u : ℕ) (v : ℕ → ℕ) (s a : ℕ) :
    productNZ u v s a = mon u v s a := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    rw [productNZ,mon]
    by_cases h : a = 0
    · simp [h]
    · by_cases hw : v a.log2 = 0 <;> simp [h,hw,ih]

def emitNZ (n : ℕ) (v : ℕ → ℕ) : Program → Program
  | [] => []
  | (a,w)::p =>
    let z := productNZ (ones n) v a a
    if z = 0 then emitNZ n v p else (z,w)::emitNZ n v p

theorem emitNZ_ok {v : ℕ → ℕ} {x y : ℕ} (hx : x < 2^n)
    (hv : ∀ i, (v i).testBit x = y.testBit i) (p : Program) :
    val x (emitNZ n v p) = applyProg y p := by
  rw [← expand_ok hx hv]
  induction p with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,w⟩
    rw [emitNZ,expand,product_eq]
    dsimp only
    split
    · next hz => simp [hz,val,ih]
    · simp only [val,ih]

def runQ (n d e : ℕ) (p q c : PairCode) : PairCode :=
  let v := pairBits (d+e) (inBits d p) (inBits d q)
  (emitNZ n v c.1, emitNZ n v c.2)

section
variable (hx : x < 2^n)

include hx in
theorem runQ_ok (d e : ℕ) (p q c : PairCode) :
    atX x (runQ n d e p q c) = runCode d e c (atX x p) (atX x q) := by
  have hh (t : PairCode) : ∀ i, (inBits d t i).testBit x =
      (catBits d (val x t.2) (val x t.1)).testBit i :=
    pair_ok (fun i => plane_ok x i t.2) (fun i => plane_ok x i t.1) d
  have hc := pair_ok (hh p) (hh q) (d+e)
  exact Prod.ext (emitNZ_ok hx hc _) (emitNZ_ok hx hc _)

def gatherQ (n d e : ℕ) (T : List ℕ) (p q : PairCode) (v : Program) :
    {l : ℕ} → (Fin l → PairCode) → ℕ → PairCode
  | 0, _, _ => ([],[])
  | _+1, f, i =>
    plus T (pick (plane i v) (runQ n d e p q (f 0))) (gatherQ n d e T p q v (Fin.tail f) (i+1))

include hx in
theorem at_gatherQ {l : ℕ} (d e : ℕ) (T : List ℕ) (p q : PairCode)
    (v : Program) (f : Fin l → PairCode) (i : ℕ) :
    atX x (gatherQ n d e T p q v f i) =
      Fast.total d e T (atX x p) (atX x q) f (val x v >>> i) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [gatherQ,at_plus,at_pick,plane_ok,runQ_ok hx,ih]
    conv => rhs; rw [Fast.total]
    simp only [Nat.testBit_shiftRight,Nat.add_zero,← Nat.shiftRight_add]
    cases hv : (val x v).testBit i <;> simp [cadd,(bits_add T).zero]


def bothQ {m : ℕ} (B : Bank m) (n d e : ℕ) (v : Program) (p q : PairCode) : PairCode :=
  plus B.D.T (runQ n d e p q B.base) (gatherQ n d e B.D.T p q v B.col 0)

include hx in
theorem at_bothQ {m : ℕ} (B : Bank m) (d e : ℕ) (v : Program) (p q : PairCode) :
    atX x (bothQ B n d e v p q) = B.atWord d e (val x v) (atX x p) (atX x q) := by
  rw [bothQ,at_plus,runQ_ok hx,at_gatherQ hx,Nat.shiftRight_zero]
  rfl


#print axioms at_bothQ

end
end Gruppen2048.Binary.Fourth.Layer.Peak.Batch
