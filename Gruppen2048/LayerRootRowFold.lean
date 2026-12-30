module

public import Gruppen2048.LayerSymbolCompactGate

/-! Drop the constant input bits before expanding the upper polynomial. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Fast

variable {d e n : ℕ}

def varying : Program → ℕ
  | [] => 0
  | (a,v)::p => if a = 0 then varying p else v ||| varying p

theorem fixedBit (x : ℕ) (p : Program) (i : ℕ) (hi : (varying p).testBit i = false) :
    (applyProg x p).testBit i = (applyProg 0 p).testBit i := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,v⟩
    by_cases ha : a = 0
    · simp [varying,ha] at hi
      simp [applyProg,ha,Nat.testBit_xor,ih hi]
    · simp [varying,ha,Nat.testBit_or] at hi
      rw [applyProg,applyProg,Nat.testBit_xor,Nat.testBit_xor,ih hi.2]
      split <;> simp [Ne.symm ha,hi.1]

def restrictTerms (base mask : ℕ) : Program → Program
  | [] => []
  | (a,v)::p =>
    let t := restrictTerms base mask p
    if (base ||| mask) &&& a = a then ins (mask &&& a) v t else t

theorem restrictTest (x base mask a : ℕ)
    (hx : ∀ i, mask.testBit i = false → x.testBit i = base.testBit i) :
    x &&& a = a ↔ (base ||| mask) &&& a = a ∧ x &&& (mask &&& a) = mask &&& a := by
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      have hi := congrArg (fun z : ℕ => z.testBit i) h <;>
      simp only [Nat.testBit_land,Nat.testBit_or] at hi ⊢
    · cases hm : mask.testBit i
      · rw [hx i hm] at hi
        simpa using hi
      · simp
    · cases hm : mask.testBit i <;> simp [hi]
  · rintro ⟨h1,h2⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have hu := congrArg (fun z : ℕ => z.testBit i) h1
    have hv := congrArg (fun z : ℕ => z.testBit i) h2
    simp only [Nat.testBit_land,Nat.testBit_or] at hu hv ⊢
    cases hm : mask.testBit i
    · rw [hx i hm]
      simpa [hm] using hu
    · simpa [hm] using hv

theorem eval_restrict (x : ℕ) (p q : Program) :
    applyProg (applyProg x p) (restrictTerms (applyProg 0 p) (varying p) q) =
      applyProg (applyProg x p) q := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    rcases z with ⟨a,v⟩
    rw [restrictTerms,applyProg]
    simp only [restrictTest _ _ _ a (fixedBit x p)]
    split
    · next ht => rw [eval_ins,ih]; simp [ht]
    · next ht => simp [ht,ih]

def shortSub (p q : Program) :=
  sub p (restrictTerms (applyProg 0 p) (varying p) q)

theorem eval_shortSub (x : ℕ) (p q : Program) :
    applyProg x (shortSub p q) = applyProg (applyProg x p) q := by
  rw [shortSub,eval_sub,eval_restrict]

def shortRun (d e : ℕ) (c : PairCode) (p q : HWord) : PairCode :=
  if p.1.all (fun z => z.1 == 0) && q.1.all (fun z => z.1 == 0) then
    run d e c p q
  else
    let v := norm (cat (d+e) (cat d (lit p.2) p.1) (cat d (lit q.2) q.1))
    (shortSub v c.1,shortSub v c.2)

theorem eval_shortRun (x : ℕ) (c : PairCode) (p q : HWord) :
    read x (shortRun d e c p q) = runCode d e c (readW x p) (readW x q) := by
  unfold shortRun
  split
  · exact eval_run x c p q
  · simp [read,runCode,arg,readW,eval_shortSub]

def shortAt (B : Bank n) (d e : ℕ) (v : Program) : F2 := fun p q =>
  add B.D.T (shortRun d e B.base p q) (accum d e B.D.T p q v B.col 0)

theorem eval_shortAt (x : ℕ) (B : Bank n) (v : Program) (p q : HWord) :
    read x (shortAt B d e v p q) =
      B.atWord d e (applyProg x v) (readW x p) (readW x q) := by
  rw [shortAt,eval_add,eval_shortRun,eval_accum,Nat.shiftRight_zero]
  rfl

#print axioms eval_shortAt
end Gruppen2048.Binary.Fourth.Layer.Symbol
