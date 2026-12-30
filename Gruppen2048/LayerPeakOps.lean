module

public import Gruppen2048.LayerPeakBits

/-! Bitweise Überträge, lineare Abbildungen und Gleichheitsprüfung. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h : ℕ}


def slice (s : ℕ) : Program → Program
  | [] => []
  | (u,v)::q => (u &&& s,v)::slice s q

def carries (p q : Program) : List ℕ → ℕ → Program
  | [],_ => []
  | c::cs,i => if c = 0 then carries p q cs (i+1) else
      (plane i p &&& plane i q,c)::carries p q cs (i+1)

def plus (T : List ℕ) (p q : PairCode) : PairCode :=
  (p.1 ++ q.1,p.2 ++ q.2 ++ carries p.1 q.1 T 0)

def diff (D : Deck) (p q : PairCode) : PairCode :=
  plus D.T p (q.1,q.2 ++ lmap (applyBits D.T) q.1)

def atX (x : ℕ) (p : PairCode) : RawWord := (val x p.1,val x p.2)
def tbl (n : ℕ) (p : PairCode) : PairCode := (table n p.1,table n p.2)

def blank (p : Program) : Bool :=
  (List.range ((bound p).log2+1)).all fun i => plane i p == 0
def eqP (p q : PairCode) := blank (p.1++q.1) && blank (p.2++q.2)

variable (x : ℕ)

@[simp] theorem val_cat (p q : Program) : val x (p++q) = val x p ^^^ val x q := by
  induction p with
  | nil => simp [val]
  | cons z p ih => rw [List.cons_append,val,ih,val,Nat.xor_assoc]

theorem val_map {f : ℕ → ℕ} (h : AdditiveX f) (p : Program) :
    val x (lmap f p) = f (val x p) := by
  induction p with
  | nil => exact h.zero.symm
  | cons z p ih =>
    rw [lmap,Symbol.push,val,h]
    split
    · next he => rw [ih]; split <;> simp [h.zero,he]
    · rw [val,ih]; split <;> simp [h.zero]

@[simp] theorem val_bits (T : List ℕ) (p : Program) :
    val x (lmap (applyBits T) p) = applyBits T (val x p) := val_map x (bits_add T) p

@[simp] theorem val_slice (s : ℕ) (p : Program) :
    val x (slice s p) = if s.testBit x then val x p else 0 := by
  induction p with
  | nil => simp [val,slice]
  | cons a p ih =>
    rw [slice,val,ih,val,Nat.testBit_land]
    cases s.testBit x <;> simp

theorem val_carries (p q : Program) (T : List ℕ) (i : ℕ) :
    val x (carries p q T i) = applyBits T ((val x p &&& val x q) >>> i) := by
  induction T generalizing i with
  | nil => rfl
  | cons a T ih =>
    rw [carries,applyBits]
    split
    · next ha => simp [ha,ih,Nat.shiftRight_add]
    · rw [val,ih,Nat.shiftRight_add,Nat.testBit_land,plane_ok,plane_ok]
      simp only [Nat.testBit_shiftRight,Nat.add_zero,Nat.testBit_land]

@[simp] theorem at_plus (T : List ℕ) (p q : PairCode) :
    atX x (plus T p q) = cadd T (atX x p) (atX x q) := by
  simp [atX,plus,cadd,val_carries,Nat.xor_assoc]

@[simp] theorem at_diff (D : Deck) (p q : PairCode) :
    atX x (diff D p q) = D.sub (atX x p) (atX x q) := by
  rw [diff,at_plus]
  simp [atX,Deck.sub,cneg]

theorem at_tbl (hx : x < 2^n) (p : PairCode) : atX x (tbl n p) = Symbol.read x p := by
  simp [atX,tbl,Symbol.read,table_ok hx]

theorem blank_ok {p : Program} (h : blank p = true) : val x p = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < (bound p).log2 + 1
  · have hz : plane i p = 0 := beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    rw [← plane_ok,hz,Nat.zero_testBit]
  · have hz : (bound p).testBit i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega)))
    clear h hi
    induction p with
    | nil => simp [val]
    | cons a p ih =>
      simp only [bound,Nat.testBit_or,Bool.or_eq_false_iff] at hz
      rw [val,Nat.testBit_xor,ih hz.2]
      split <;> simp [hz.1]

theorem eqP_ok {p q : PairCode} (h : eqP p q = true) : atX x p = atX x q := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have hh := blank_ok x hl
  have ht := blank_ok x hr
  rw [val_cat,xor_zero_iff] at hh ht
  exact Prod.ext hh ht

#print axioms eqP_ok
end Gruppen2048.Binary.Fourth.Layer.Peak
