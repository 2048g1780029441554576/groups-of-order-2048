module

public import Gruppen2048.LayerSymbolRing

/-! Einsetzen von Wortpolynomen, auch für variable Korrekturen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


def bounded (n : ℕ) (p : Program) := lmap (fun v => v % 2^n) p
def up (n : ℕ) (p : Program) := lmap (fun v => v <<< n) p
def down (n : ℕ) (p : Program) := lmap (fun v => v >>> n) p
def cat (n : ℕ) (p q : Program) := bounded n p ++ up n q

variable (x : ℕ)

@[simp] theorem eval_bounded (n : ℕ) (p : Program) :
    applyProg x (bounded n p) = applyProg x p % 2^n :=
  eval_map x (fun _ _ => Nat.xor_mod_two_pow) p
@[simp] theorem eval_up (n : ℕ) (p : Program) :
    applyProg x (up n p) = applyProg x p <<< n :=
  eval_map x (fun _ _ => Nat.shiftLeft_xor_distrib) p
@[simp] theorem eval_down (n : ℕ) (p : Program) :
    applyProg x (down n p) = applyProg x p >>> n :=
  eval_map x (fun _ _ => Nat.shiftRight_xor_distrib) p
@[simp] theorem eval_cat (n : ℕ) (p q : Program) :
    applyProg x (cat n p q) = catBits n (applyProg x p) (applyProg x q) := by
  simp [cat,catBits]

def mono (p : Program) (q : Program) : ℕ → ℕ → Program
  | 0, _ => q
  | s+1, a => if a = 0 then q else
    gate a.log2 p (mono p q s (a - 2^a.log2))

theorem eval_mono (p q : Program) (s a : ℕ) (ha : a ≤ s) :
    applyProg x (mono p q s a) =
      if applyProg x p &&& a = a then applyProg x q else 0 := by
  induction s generalizing a with
  | zero => have : a = 0 := by omega
            simp [mono,this]
  | succ s ih =>
    rw [mono]
    split
    · next hz => simp [hz]
    · next hn =>
      have h := Nat.log2_self_le hn
      have hh := Nat.lt_log2_self (n:=a)
      rw [pow_succ] at hh
      have hp := Nat.two_pow_pos a.log2
      have hm : a-2^a.log2 < 2^a.log2 := by omega
      have he : 2^a.log2 ||| (a-2^a.log2) = a := by
        simpa [Nat.add_sub_of_le h] using (Nat.two_pow_add_eq_or_of_lt hm 1).symm
      rw [eval_gate,ih _ (by omega)]
      have hh' := land_or (applyProg x p) (2^a.log2) (a-2^a.log2)
      rw [he,land_pow] at hh'
      simp only [hh']
      by_cases hs : (applyProg x p).testBit a.log2 = true <;> simp [hs]

def bound : Program → ℕ
  | [] => 0
  | (_,v)::p => v ||| bound p

theorem bound_bit (p : Program) (i : ℕ) (hi : (bound p).testBit i = false) :
    (applyProg x p).testBit i = false := by
  induction p with
  | nil => simp [applyProg]
  | cons a p ih =>
    simp only [bound,Nat.testBit_or,Bool.or_eq_false_iff] at hi
    rw [applyProg,Nat.testBit_xor,ih hi.2]
    split <;> simp [hi.1]

def put (p : Program) (a : ℕ) (q : Program) :=
  if bound p &&& a = a then mono p q a a else []

@[simp] theorem eval_put (p : Program) (a : ℕ) (q : Program) :
    applyProg x (put p a q) = if applyProg x p &&& a = a then applyProg x q else 0 := by
  unfold put
  split
  · exact eval_mono _ _ _ _ _ le_rfl
  · next hn =>
    rw [applyProg,if_neg]
    intro he
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    have hh := congrArg (fun z : ℕ => z.testBit i) he
    simp only [Nat.testBit_land] at hh ⊢
    cases hv : (bound p).testBit i
    · rwa [bound_bit x p i hv] at hh
    · simp

def sub (p : Program) : Program → Program
  | [] => []
  | (a,v)::q => put p a (lit v) ++ sub p q

@[simp] theorem eval_sub (p q : Program) :
    applyProg x (sub p q) = applyProg (applyProg x p) q := by
  induction q with
  | nil => rfl
  | cons a q ih => rw [sub,eval_append,eval_put,eval_lit,ih,applyProg]

abbrev Extra := List (ℕ × Program)

def injectAt (p : Program) : Extra → Program
  | [] => []
  | (a,q)::l => put p a q ++ injectAt p l

def coeff (x : ℕ) (l : Extra) : Program := l.map fun t => (t.1,applyProg x t.2)

@[simp] theorem eval_inject (p : Program) (l : Extra) :
    applyProg x (injectAt p l) = applyProg (applyProg x p) (coeff x l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [injectAt,eval_append,eval_put,ih]
    rfl

def varsAt (i : ℕ) : ℕ → Program
  | 0 => []
  | n+1 => (2^i,1)::(up 1 (varsAt (i+1) n))

theorem eval_varsAt (i n : ℕ) :
    applyProg x (varsAt i n) = (x >>> i) % 2^n := by
  induction n generalizing i with
  | zero => simp [varsAt,applyProg,Nat.mod_one]
  | succ n ih =>
    rw [varsAt,applyProg,eval_up,ih]
    simp only [land_pow]
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.add_zero]
      cases hv : x.testBit i <;> simp [hv]
    | succ j =>
      have hz : (if x.testBit i then 1 else 0 : ℕ).testBit (j+1) = false := by
        split <;> rw [Nat.testBit_succ] <;> simp
      rw [Nat.testBit_xor,hz,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
      simp [Nat.add_assoc,Nat.add_comm 1]

#print axioms eval_sub
end Gruppen2048.Binary.Fourth.Layer.Symbol
