module

public import Gruppen2048.PcSymbolBase

/-!
# Schnelle Parität durch Faltung

Die Parität einer Zahl unterhalb von `2 ^ (2 ^ k)` wird durch `k`-maliges
Falten mit Verschiebungen und bitweisem XOR berechnet. Für Zahlen
unterhalb von `2 ^ 128` genügen sieben Faltungen. Der Kern rechnet dabei
nur mit wenigen Operationen auf großen Literalen.

Die Definitionen liegen im Namensraum `Gruppen2048.PC`, also direkt neben
`parity`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Faltet nacheinander mit den Verschiebungen `2^(k-1), ..., 2, 1`. -/
def foldParity : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => foldParity k (x ^^^ (x >>> (2^k)))

/-- Schnelle Parität: unterhalb von `2 ^ 128` durch Faltung, sonst rekursiv. -/
def fastParity (x : ℕ) : Bool :=
  if x < 2 ^ 128 then (foldParity 7 x).testBit 0 else parity x

theorem foldParity_zero (x : ℕ) : foldParity 0 x = x := rfl

theorem foldParity_succ (k x : ℕ) :
    foldParity (k + 1) x = foldParity k (x ^^^ (x >>> (2^k))) := rfl

/-- Die Rechtsverschiebung ist mit bitweisem XOR verträglich. -/
theorem parityFold_shiftRight_xor (a b n : ℕ) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

/-- Verschiebung eines einzelnen Faltungsschritts. -/
theorem parityFold_shiftRight_step (x s i : ℕ) :
    (x ^^^ (x >>> s)) >>> i = (x >>> i) ^^^ (x >>> (i + s)) := by
  rw [parityFold_shiftRight_xor, ← Nat.shiftRight_add, Nat.add_comm s i]

/-- Abspalten des untersten Bits der verschobenen Zahl. -/
theorem parity_shiftRight_step (x i : ℕ) :
    parity (x >>> i) = (x.testBit i ^^ parity (x >>> (i + 1))) := by
  rw [parity_step (x >>> i), Nat.testBit_shiftRight, Nat.add_zero,
    ← Nat.shiftRight_add]

/-- Invariante der Faltung: Bit `i` ist die Parität des Bitfensters
der Länge `2^k` ab Position `i`. -/
theorem foldParity_testBit (k : ℕ) : ∀ x i : ℕ,
    (foldParity k x).testBit i =
      (parity (x >>> i) ^^ parity (x >>> (i + 2^k))) := by
  induction k with
  | zero =>
    intro x i
    change x.testBit i = (parity (x >>> i) ^^ parity (x >>> (i + 1)))
    rw [parity_shiftRight_step x i]
    exact (show ∀ a b : Bool, a = ((a ^^ b) ^^ b) by decide) _ _
  | succ k ih =>
    intro x i
    -- Zwei Fenster der Länge `2^k` ergeben ein Fenster der Länge `2^(k+1)`.
    have hpow : i + 2^(k+1) = i + 2^k + 2^k := by
      omega
    rw [foldParity_succ, ih, parityFold_shiftRight_step x (2^k) i,
      parityFold_shiftRight_step x (2^k) (i + 2^k), parity_xor, parity_xor, hpow]
    -- Die beiden mittleren Terme heben sich auf.
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) by decide) _ _ _

/-- Für `x < 2 ^ (2 ^ k)` liefert Bit `0` nach `k` Faltungen die Parität. -/
theorem foldParity_testBit_zero (k x : ℕ) (h : x < 2 ^ (2 ^ k)) :
    (foldParity k x).testBit 0 = parity x := by
  have hz : x >>> (0 + 2^k) = 0 := by
    rw [Nat.zero_add, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h
  rw [foldParity_testBit, hz, parity_zero, Nat.shiftRight_zero, Bool.xor_false]

/-- Die schnelle Parität stimmt mit der rekursiven Parität überein. -/
theorem fastParity_spec (x : ℕ) : fastParity x = parity x := by
  have e : (2 : ℕ) ^ 7 = 128 := rfl
  unfold fastParity
  split
  · rename_i h
    exact foldParity_testBit_zero 7 x (by rw [e]; exact h)
  · rfl

/-- Schnelle Auswertung der Parität einer maskierten Zahl. -/
theorem fastParity_mask (a bits : ℕ) :
    fastParity (a &&& bits) = parity (a &&& bits) :=
  fastParity_spec _

/-- Die schnelle Parität ist additiv bezüglich XOR. -/
theorem fastParity_xor (a b : ℕ) :
    fastParity (a ^^^ b) = (fastParity a ^^ fastParity b) := by
  rw [fastParity_spec, fastParity_spec, fastParity_spec, parity_xor]

end Gruppen2048.PC
