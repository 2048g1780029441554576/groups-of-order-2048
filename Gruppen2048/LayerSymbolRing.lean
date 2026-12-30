module

public import Gruppen2048.LayerMotionExplain

/-! Rechnen mit dünn besetzten Polynomen über der Booleschen Algebra. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


def push (i v : ℕ) (p : Program) := if v = 0 then p else (i,v)::p
def lit (v : ℕ) := push 0 v []
def lmap (f : ℕ → ℕ) : Program → Program
  | [] => []
  | (a,v)::p => push a (f v) (lmap f p)

def times1 (f : ℕ → ℕ → ℕ) (a v : ℕ) : Program → Program
  | [] => []
  | (b,w)::q => push (a ||| b) (f v w) (times1 f a v q)

def times (f : ℕ → ℕ → ℕ) (q : Program) : Program → Program
  | [] => []
  | (a,v)::p => times1 f a v q ++ times f q p

def both (p q : Program) := times (· &&& ·) q p
def gate (i : ℕ) (p q : Program) := times (fun a b => if a.testBit i then b else 0) q p

def ins (a v : ℕ) : Program → Program
  | [] => push a v []
  | (b,w)::q =>
    if a = b then push a (v ^^^ w) q
    else if a < b then push a v ((b,w)::q) else (b,w)::ins a v q

def norm : Program → Program
  | [] => []
  | (a,v)::p => ins a v (norm p)

def same (p q : Program) : Bool := (norm (p++q)).isEmpty

variable (x : ℕ)

@[simp] theorem eval_append (p q : Program) :
    applyProg x (p++q) = applyProg x p ^^^ applyProg x q := by
  induction p with
  | nil => simp [applyProg]
  | cons a p ih => simp only [List.cons_append,applyProg,ih,Nat.xor_assoc]

theorem eval_push (a v : ℕ) (p : Program) :
    applyProg x (push a v p) = (if x &&& a = a then v else 0) ^^^ applyProg x p := by
  unfold push
  split <;> simp_all [applyProg]

@[simp] theorem eval_lit (v : ℕ) : applyProg x (lit v) = v := by
  simp [lit,eval_push,applyProg]

def AdditiveX (f : ℕ → ℕ) : Prop := ∀ a b, f (a ^^^ b) = f a ^^^ f b

theorem AdditiveX.zero {f : ℕ → ℕ} (h : AdditiveX f) : f 0 = 0 := by
  simpa only [Nat.xor_self] using h 0 0

theorem eval_map {f : ℕ → ℕ} (h : AdditiveX f) (p : Program) :
    applyProg x (lmap f p) = f (applyProg x p) := by
  induction p with
  | nil => exact h.zero.symm
  | cons a p ih =>
    rw [lmap,eval_push,ih,applyProg,h]
    split <;> simp [h.zero]

theorem eval_times1 {f : ℕ → ℕ → ℕ} (hr : ∀ a, AdditiveX (f a)) (a v : ℕ) (q : Program) :
    applyProg x (times1 f a v q) = if x &&& a = a then f v (applyProg x q) else 0 := by
  induction q with
  | nil => simp [times1,applyProg,(hr v).zero]
  | cons b q ih =>
    rw [times1,eval_push,ih,applyProg,hr v]
    simp only [land_or]
    by_cases h : x &&& a = a <;> by_cases k : x &&& b.1 = b.1 <;> simp [h,k,(hr v).zero]

theorem eval_times {f : ℕ → ℕ → ℕ} (hl : ∀ b, AdditiveX (fun a => f a b))
    (hr : ∀ a, AdditiveX (f a)) (p q : Program) :
    applyProg x (times f q p) = f (applyProg x p) (applyProg x q) := by
  induction p with
  | nil => exact (hl _).zero.symm
  | cons a p ih =>
    rw [times,eval_append,eval_times1 x hr,ih,applyProg,show ∀ u v, f (u ^^^ v) (applyProg x q) = f u (applyProg x q) ^^^ f v (applyProg x q) from hl _]
    split
    · rfl
    · exact congrArg (· ^^^ f (applyProg x p) (applyProg x q)) (hl _).zero.symm

@[simp] theorem eval_both (p q : Program) :
    applyProg x (both p q) = applyProg x p &&& applyProg x q :=
  eval_times x (fun _ _ _ => Nat.and_xor_distrib_right) (fun _ _ _ => Nat.and_xor_distrib_left) p q

theorem sel_add (i v : ℕ) : AdditiveX (fun a => if a.testBit i then v else 0) := by
  intro a b
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

@[simp] theorem eval_gate (i : ℕ) (p q : Program) :
    applyProg x (gate i p q) = if (applyProg x p).testBit i then applyProg x q else 0 := by
  refine eval_times (f:=fun a b => if a.testBit i then b else 0) x (sel_add i) ?_ p q
  intro a b c
  split <;> simp

theorem eval_ins (a v : ℕ) (p : Program) :
    applyProg x (ins a v p) = (if x &&& a = a then v else 0) ^^^ applyProg x p := by
  induction p with
  | nil => exact eval_push x a v []
  | cons b p ih =>
    rcases b with ⟨b,w⟩
    rw [ins]
    split
    · next he =>
      subst b
      rw [eval_push,applyProg]
      split <;> simp [Nat.xor_assoc]
    · split
      · exact eval_push _ _ _ _
      · rw [applyProg,ih,applyProg,← Nat.xor_assoc,Nat.xor_comm _ (if x &&& a = a then v else 0),Nat.xor_assoc]

@[simp] theorem eval_norm (p : Program) : applyProg x (norm p) = applyProg x p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [norm,eval_ins,ih,applyProg]

theorem xor_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (· ^^^ b) h
  · rintro rfl; exact Nat.xor_self _

theorem same_ok {p q : Program} (h : same p q = true) : applyProg x p = applyProg x q := by
  have he : norm (p++q) = [] := List.isEmpty_iff.mp h
  have hs := congrArg (applyProg x) he
  rwa [eval_norm,eval_append,applyProg,xor_zero_iff] at hs

theorem bits_add (cs : List ℕ) : AdditiveX (applyBits cs) := by
  intro a b
  induction cs generalizing a b with
  | nil => simp [applyBits]
  | cons c cs ih =>
    rw [applyBits,applyBits,applyBits,Nat.shiftRight_xor_distrib,ih,show (if (a ^^^ b).testBit 0 then c else 0) = (if a.testBit 0 then c else 0) ^^^ (if b.testBit 0 then c else 0) from sel_add 0 c a b]
    simp only [Nat.xor_assoc]
    rw [← Nat.xor_assoc (if b.testBit 0 then c else 0),Nat.xor_comm _ (applyBits cs (a >>> 1)),Nat.xor_assoc]

@[simp] theorem eval_bits (cs : List ℕ) (p : Program) :
    applyProg x (lmap (applyBits cs) p) = applyBits cs (applyProg x p) :=
  eval_map x (bits_add cs) p

#print axioms same_ok
end Gruppen2048.Binary.Fourth.Layer.Symbol
