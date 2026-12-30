module

public import Gruppen2048.LayerPeakOps
public import Gruppen2048.LayerRootRowFilter

/-! Gleichzeitige Auswertung aller Spalten. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h : ℕ}


def evalRow (n d e : ℕ) (p q : HWord) (c : PairCode) : PairCode :=
  if p.1.all (fun z => z.1 == 0) && q.1.all (fun z => z.1 == 0) then
    tbl n (Symbol.run d e c p q)
  else
    let a := cat (d+e) (cat d (lit p.2) p.1) (cat d (lit q.2) q.1)
    let w := table n a
    let f := fun t => expand n (fun i => plane i w)
      (restrictTerms (applyProg 0 a) (varying a) t)
    (f c.1,f c.2)

variable {x : ℕ} (hx : x < 2^n)

include hx in
theorem evalRow_ok (d e : ℕ) (p q : HWord) (c : PairCode) :
    atX x (evalRow n d e p q c) = runCode d e c (Symbol.readW x p) (Symbol.readW x q) := by
  unfold evalRow
  split
  · rw [at_tbl x hx,eval_run]
  · have hh (v t : Program) :
        val x (expand n (fun i => plane i (table n v))
          (restrictTerms (applyProg 0 v) (varying v) t)) = applyProg (applyProg x v) t := by
      rw [expand_ok (y:=applyProg x v) hx (by intro i; rw [plane_ok,table_ok hx]),eval_restrict]
    simp only [atX,hh]
    simp only [eval_cat,eval_lit,runCode,arg,Symbol.readW]

def pick (s : ℕ) (v : PairCode) : PairCode := (slice s v.1,slice s v.2)

theorem at_pick (x s : ℕ) (v : PairCode) : atX x (pick s v) =
    if s.testBit x then atX x v else (0,0) := by
  simp only [atX,pick,val_slice]
  split <;> rfl

def gather (n d e : ℕ) (T : List ℕ) (p q : HWord) (v : Program) :
    {l : ℕ} → (Fin l → PairCode) → ℕ → PairCode
  | 0, _, _ => ([],[])
  | _+1, f, i =>
    plus T (pick (plane i v) (evalRow n d e p q (f 0))) (gather n d e T p q v (Fin.tail f) (i+1))

include hx in
theorem at_gather {l : ℕ} (d e : ℕ) (T : List ℕ) (p q : HWord)
    (v : Program) (f : Fin l → PairCode) (i : ℕ) :
    atX x (gather n d e T p q v f i) =
      Fast.total d e T (Symbol.readW x p) (Symbol.readW x q) f (val x v >>> i) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [gather,at_plus,at_pick,plane_ok,evalRow_ok hx,ih]
    conv => rhs; rw [Fast.total]
    simp only [Nat.testBit_shiftRight,Nat.add_zero,← Nat.shiftRight_add]
    cases hv : (val x v).testBit i <;> simp [cadd,(bits_add T).zero]

def bankAt (B : Bank n) (d e : ℕ) (v : Program) : F2 := fun p q =>
  plus B.D.T (evalRow n d e p q B.base) (gather n d e B.D.T p q v B.col 0)

def shortAt (B : Bank n) (d e : ℕ) (v : Program) : F2 := fun p q =>
  let m := clearMask d e p.2 q.2
  if m = 0 then bankAt B d e v p q else bankAt (B.trim m) d e v p q

include hx in
theorem at_bank (B : Bank n) (d e : ℕ) (v : Program) (p q : HWord) :
    atX x (bankAt B d e v p q) =
      B.atWord d e (val x v) (Symbol.readW x p) (Symbol.readW x q) := by
  rw [bankAt,at_plus,evalRow_ok hx,at_gather hx,Nat.shiftRight_zero]
  rfl

include hx in
theorem at_short (B : Bank n) (d e : ℕ) (v : Program) (p q : HWord) :
    atX x (shortAt B d e v p q) =
      B.atWord d e (val x v) (Symbol.readW x p) (Symbol.readW x q) := by
  unfold shortAt
  dsimp only
  split
  · exact at_bank hx _ _ _ _ _ _
  · rw [at_bank hx]
    exact B.trim_at d e _ (Symbol.readW x p) (Symbol.readW x q)

#print axioms at_short
end Gruppen2048.Binary.Fourth.Layer.Peak
