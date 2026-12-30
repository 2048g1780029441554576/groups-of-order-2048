module

public import Gruppen2048.LayerRootRowSame

/-! Cancel equal masks at each multiplication, before the next factor is expanded. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Fast
variable {d e n : ℕ}

def selectGate (i : ℕ) (q : Program) : Program → Program
  | [] => []
  | (a,v)::p =>
    if v.testBit i then times1 (fun _ z => z) a v q ++ selectGate i q p
    else selectGate i q p

theorem eval_selectGate (x i : ℕ) (p q : Program) :
    applyProg x (selectGate i q p) = applyProg x (gate i p q) := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,v⟩
    rw [selectGate,gate,times,eval_append,eval_times1 x (fun t a b => by split <;> simp)]
    split
    · next ht =>
      rw [eval_append,eval_times1 x (fun _ _ _ => rfl),ih]
      simp only [ht,↓reduceIte,gate]
    · next ht =>
      rw [ih]
      simp [ht,gate]

def mergedMono (p q : Program) : ℕ → ℕ → Program
  | 0, _ => q
  | s+1, a => if a = 0 then q else
    norm (selectGate a.log2 (mergedMono p q s (a - 2^a.log2)) p)

theorem eval_mergedMono (x : ℕ) (p q : Program) (s a : ℕ) :
    applyProg x (mergedMono p q s a) = applyProg x (mono p q s a) := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    rw [mergedMono,mono]
    split
    · rfl
    · rw [eval_norm,eval_selectGate,eval_gate,eval_gate,ih]

def mergedSub (p : Program) : Program → Program
  | [] => []
  | (a,v)::q =>
    let t := mergedSub p q
    if bound p &&& a = a then mergedMono p (lit v) a a ++ t else t

theorem eval_mergedSub (x : ℕ) (p q : Program) :
    applyProg x (mergedSub p q) = applyProg x (sub p q) := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    rcases z with ⟨a,v⟩
    rw [mergedSub,sub,put]
    dsimp only
    split
    · rw [eval_append,eval_append,eval_mergedMono,ih]
    · exact ih

def mergedRun (d e : ℕ) (c : PairCode) (p q : HWord) : PairCode :=
  if p.1.all (fun z => z.1 == 0) && q.1.all (fun z => z.1 == 0) then
    run d e c p q
  else
    let v := norm (cat (d+e) (cat d (lit p.2) p.1) (cat d (lit q.2) q.1))
    let reduce := fun t => mergedSub v (restrictTerms (applyProg 0 v) (varying v) t)
    (reduce c.1,reduce c.2)

theorem eval_mergedRun (x : ℕ) (c : PairCode) (p q : HWord) :
    read x (mergedRun d e c p q) = runCode d e c (readW x p) (readW x q) := by
  unfold mergedRun
  split
  · exact eval_run x c p q
  · simp only [read,eval_mergedSub,eval_sub,eval_restrict]
    simp [runCode,arg,readW]

def mergedAt (B : Bank n) (d e : ℕ) (v : Program) : F2 := fun p q =>
  add B.D.T (mergedRun d e B.base p q) (accum d e B.D.T p q v B.col 0)

theorem eval_mergedAt (x : ℕ) (B : Bank n) (v : Program) (p q : HWord) :
    read x (mergedAt B d e v p q) =
      B.atWord d e (applyProg x v) (readW x p) (readW x q) := by
  rw [mergedAt,eval_add,eval_mergedRun,eval_accum,Nat.shiftRight_zero]
  rfl

#print axioms eval_mergedAt
end Gruppen2048.Binary.Fourth.Layer.Symbol
