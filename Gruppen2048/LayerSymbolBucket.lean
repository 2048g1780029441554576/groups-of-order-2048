module

public import Gruppen2048.LayerSymbolTests

/-! Getrennte Prüfung von Koeffizientenklassen. Jede Maske bleibt vollständig in einer Klasse. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


def part (i : ℕ) (b : Bool) : Program → Program
  | [] => []
  | (a,v)::p => if (a*2654435761).testBit i = b then (a,v)::part i b p else part i b p

theorem partition (x i : ℕ) (p : Program) :
    applyProg x p = applyProg x (part i false p) ^^^ applyProg x (part i true p) := by
  induction p with
  | nil => simp [part,applyProg]
  | cons a p ih =>
    rcases a with ⟨a,v⟩
    rw [applyProg,ih,part,part]
    cases (a*2654435761).testBit i <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
      ↓reduceIte,applyProg,Nat.xor_assoc]
    rw [← Nat.xor_assoc,Nat.xor_comm _ (applyProg x (part i false p)),Nat.xor_assoc]

def test : ℕ → Program → Bool
  | 0, p => (norm p).isEmpty
  | t+1, p => if p.isEmpty then true else
    test t (part (26+t) false p) && test t (part (26+t) true p)

theorem test_ok (x : ℕ) {t : ℕ} {p : Program} (ht : test t p = true) : applyProg x p = 0 := by
  induction t generalizing p with
  | zero =>
    have he : norm p = [] := List.isEmpty_iff.mp ht
    rw [← eval_norm,he,applyProg]
  | succ t ih =>
    rw [test] at ht
    split at ht
    · next hz => rw [List.isEmpty_iff.mp hz,applyProg]
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
      rw [partition x (26+t),ih hl,ih hr,Nat.xor_zero]

def checkEq (p q : PairCode) :=
  same p.1 q.1 && test 4 (p.2 ++ q.2)

theorem checkEq_ok (x : ℕ) {p q : PairCode} (h : checkEq p q = true) : read x p = read x q := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have he := test_ok x hr
  rw [eval_append,xor_zero_iff] at he
  exact Prod.ext (same_ok x hl) he

#print axioms checkEq_ok
end Gruppen2048.Binary.Fourth.Layer.Symbol
