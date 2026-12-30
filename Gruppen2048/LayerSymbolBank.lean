module

public import Gruppen2048.LayerSymbolSub

/-! Die gemeinsame Bank auf Wortpolynomen auswerten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


abbrev HWord := Program × ℕ
abbrev F2 := HWord → HWord → PairCode

def constant (v : RawWord) : HWord := (lit v.1,v.2)
def zero : PairCode := ([],[])

def read (x : ℕ) (p : PairCode) : RawWord := (applyProg x p.1,applyProg x p.2)
def readW (x : ℕ) (p : HWord) : RawWord := (applyProg x p.1,p.2)
def carry (T : List ℕ) (p q : Program) :=
  if T.all (· == 0) then [] else lmap (applyBits T) (both p q)

def add (T : List ℕ) (p q : PairCode) : PairCode :=
  (p.1 ++ q.1,p.2 ++ q.2 ++ carry T p.1 q.1)

def minus (D : Deck) (p q : PairCode) : PairCode :=
  add D.T p (q.1,q.2 ++ lmap (applyBits D.T) q.1)

def mul (D : Deck) (p q : HWord) : HWord :=
  (p.1 ++ q.1 ++ lit (bil2 D.cr p.2 q.2),p.2 ^^^ q.2)

def run (d e : ℕ) (c : PairCode) (p q : HWord) : PairCode :=
  if p.1.all (fun z => z.1 == 0) && q.1.all (fun z => z.1 == 0) then
    let w := runCode d e c (readW 0 p) (readW 0 q)
    (lit w.1,lit w.2)
  else
  let v := cat (d+e) (cat d (lit p.2) p.1) (cat d (lit q.2) q.1)
  (sub v c.1,sub v c.2)

def useBit (i : ℕ) (p q : Program) := if q.isEmpty then [] else gate i p q

def choose (i : ℕ) (p : Program) (u : PairCode) : PairCode :=
  (useBit i p u.1,useBit i p u.2)

def accum (d e : ℕ) (T : List ℕ) (p q : HWord) (v : Program) :
    {n : ℕ} → (Fin n → PairCode) → ℕ → PairCode
  | 0, _, _ => zero
  | _+1, f, i =>
    add T (choose i v (run d e (f 0) p q)) (accum d e T p q v (Fin.tail f) (i+1))

variable {n : ℕ}
def atPoly (B : Bank n) (d e : ℕ) (v : Program) : F2 := fun p q =>
  add B.D.T (run d e B.base p q) (accum d e B.D.T p q v B.col 0)

def same2 (p q : PairCode) : Bool := same p.1 q.1 && same p.2 q.2

variable (x : ℕ)

theorem same2_ok {p q : PairCode} (h : same2 p q = true) : read x p = read x q := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  exact Prod.ext (same_ok x hl) (same_ok x hr)

@[simp] theorem eval_const (v : RawWord) : readW x (constant v) = v := by
  simp [readW,constant]

@[simp] theorem eval_zero : read x zero = (0,0) := rfl
@[simp] theorem eval_carry (T : List ℕ) (p q : Program) :
    applyProg x (carry T p q) = applyBits T (applyProg x p &&& applyProg x q) := by
  unfold carry
  split
  · next ht =>
    have hz (v : ℕ) : applyBits T v = 0 := by
      induction T generalizing v with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at ht
        simp [applyBits,ht.1,ih ht.2]
    exact (hz _).symm
  · simp

@[simp] theorem eval_add (T : List ℕ) (p q : PairCode) :
    read x (add T p q) = cadd T (read x p) (read x q) := by
  simp [read,add,cadd,Nat.xor_assoc]

@[simp] theorem eval_minus (D : Deck) (p q : PairCode) :
    read x (minus D p q) = D.sub (read x p) (read x q) := by
  rw [minus,eval_add]
  simp [Deck.sub,cneg,read]

@[simp] theorem eval_mul (D : Deck) (p q : HWord) :
    readW x (mul D p q) = D.mul (readW x p) (readW x q) := by
  simp [readW,mul,Deck.mul,Nat.xor_assoc]

@[simp] theorem eval_run (c : PairCode) (p q : HWord) :
    read x (run d e c p q) = runCode d e c (readW x p) (readW x q) := by
  have static (v : HWord) (hv : v.1.all (fun z => z.1 == 0) = true) : readW 0 v = readW x v := by
    have hh (p : Program) (h : p.all (fun z => z.1 == 0) = true) : applyProg 0 p = applyProg x p := by
      induction p with
      | nil => rfl
      | cons a p ih =>
        simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
        simp [applyProg,h.1,ih h.2]
    exact Prod.ext (hh v.1 hv) rfl
  unfold run
  split
  · next hv =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hv
    simp [read,static p hl,static q hr]
  · simp [read,runCode,arg,readW]

@[simp] theorem eval_useBit (i : ℕ) (p q : Program) :
    applyProg x (useBit i p q) = if (applyProg x p).testBit i then applyProg x q else 0 := by
  cases q with
  | nil => simp [useBit,applyProg]
  | cons a q => simp [useBit]

@[simp] theorem eval_choose (i : ℕ) (p : Program) (u : PairCode) :
    read x (choose i p u) = if (applyProg x p).testBit i then read x u else (0,0) := by
  simp only [read,choose,eval_useBit]
  split <;> rfl

theorem eval_accum (T : List ℕ) (p q : HWord) (v : Program) (f : Fin n → PairCode) (i : ℕ) :
    read x (accum d e T p q v f i) =
      total d e T (readW x p) (readW x q) f (applyProg x v >>> i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [accum,eval_add,eval_choose,eval_run,ih]
    conv => rhs; rw [Fast.total]
    dsimp only
    simp only [Nat.testBit_shiftRight,Nat.add_zero,← Nat.shiftRight_add]
    cases hv : (applyProg x v).testBit i <;> simp [cadd,(bits_add T).zero]

@[simp] theorem eval_bank (B : Bank n) (v : Program) (p q : HWord) :
    read x (atPoly B d e v p q) =
      B.atWord d e (applyProg x v) (readW x p) (readW x q) := by
  rw [atPoly,eval_add,eval_run,eval_accum,Nat.shiftRight_zero]
  rfl

#print axioms eval_bank
end Gruppen2048.Binary.Fourth.Layer.Symbol
