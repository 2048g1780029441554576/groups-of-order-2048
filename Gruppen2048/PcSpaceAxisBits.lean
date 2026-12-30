module

public import Gruppen2048.PcSpaceAxis

/-!
# Die drei Achsenprojektionen in Bitdarstellung

Eine Projektion entlang einer Geraden der ersten beiden Koordinaten ersetzt
die beiden untersten Bits durch ein einziges Bit. Alle höheren Bits rücken
um eine Stelle nach unten. Damit lässt sich die Projektion ohne Vektoren
direkt auf natürlichen Zahlen auswerten.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Das unterste Bit des Bildes unter der Projektion entlang der Achse. -/
def Axis.lowBit (s : Axis) (x : ℕ) : Bool :=
  match s with
  | .first => x.testBit 1
  | .second => x.testBit 0
  | .both => xor (x.testBit 0) (x.testBit 1)

/-- Die Projektion entlang der Achse in Bitdarstellung. -/
def Axis.reduceBits (s : Axis) (x : ℕ) : ℕ :=
  (x >>> 2) * 2 + (if s.lowBit x then 1 else 0)

/-! ## Bits einer Zahl mit angehängtem untersten Bit -/

/-- Das angehängte Bit steht an der Stelle null. -/
private theorem appendBit_testBit_zero (a : ℕ) (b : Bool) :
    (a * 2 + (if b then 1 else 0)).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b
  · exact decide_eq_false (by
      change ¬ ((a * 2 + 0) % 2 = 1)
      omega)
  · exact decide_eq_true (by
      change (a * 2 + 1) % 2 = 1
      omega)

/-- Das Abschneiden des untersten Bits macht das Anhängen rückgängig. -/
private theorem appendBit_shiftRight (a : ℕ) (b : Bool) :
    (a * 2 + (if b then 1 else 0)) >>> 1 = a := by
  rw [Nat.shiftRight_eq_div_pow]
  cases b
  · change (a * 2 + 0) / 2 ^ 1 = a
    omega
  · change (a * 2 + 1) / 2 ^ 1 = a
    omega

/-- Ein höheres Bit ist ein Bit der um eins verschobenen Zahl. -/
private theorem testBit_succ_eq_shift (y i : ℕ) :
    y.testBit (i + 1) = (y >>> 1).testBit i := by
  rw [Nat.testBit_shiftRight, Nat.add_comm 1 i]

/-- Zwei Stellen höher liest man die um zwei verschobene Zahl. -/
private theorem shift_two_testBit (x i : ℕ) :
    (x >>> 2).testBit i = x.testBit (i + 2) := by
  rw [Nat.testBit_shiftRight, Nat.add_comm 2 i]

/-! ## Bits der reduzierten Zahl -/

private theorem reduceBits_testBit_zero (s : Axis) (x : ℕ) :
    (s.reduceBits x).testBit 0 = s.lowBit x :=
  appendBit_testBit_zero (x >>> 2) (s.lowBit x)

private theorem reduceBits_shiftRight (s : Axis) (x : ℕ) :
    (s.reduceBits x) >>> 1 = x >>> 2 :=
  appendBit_shiftRight (x >>> 2) (s.lowBit x)

private theorem reduceBits_testBit_succ (s : Axis) (x i : ℕ) :
    (s.reduceBits x).testBit (i + 1) = x.testBit (i + 2) := by
  rw [testBit_succ_eq_shift, reduceBits_shiftRight, shift_two_testBit]

/-! ## Verträglichkeit mit der Vektordarstellung -/

/-- Die Bitformel berechnet genau die lineare Projektion entlang der Achse. -/
theorem Axis.project_unpack (s : Axis) (e x : ℕ) :
    s.project e (unpack (e+2) x) = unpack (e+1) (s.reduceBits x) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Axis.project_zero]
    change s.reduce (if x.testBit 0 then 1 else 0) (if x.testBit 1 then 1 else 0) =
      (if (s.reduceBits x).testBit 0 then 1 else 0 : F)
    rw [reduceBits_testBit_zero]
    cases s with
    | first => rfl
    | second => rfl
    | both =>
      -- Die Summe zweier Bits im Zweierkörper ist ihr exklusives Oder.
      change (if x.testBit 0 then 1 else 0 : F) + (if x.testBit 1 then 1 else 0 : F) =
        (if xor (x.testBit 0) (x.testBit 1) then 1 else 0 : F)
      cases x.testBit 0 <;> cases x.testBit 1 <;> decide
  | succ i =>
    rw [Axis.project_succ]
    change (if x.testBit (i.val + 2) then 1 else 0 : F) =
      (if (s.reduceBits x).testBit (i.val + 1) then 1 else 0 : F)
    rw [reduceBits_testBit_succ]

/-! ## Größenschranke -/

/-- Zwei Bits entfernen und eines anhängen verkürzt die Zahl um ein Bit. -/
private theorem shift_append_lt {e x b : ℕ} (h : x < 2^(e+2)) (hb : b ≤ 1) :
    (x >>> 2) * 2 + b < 2^(e+1) := by
  have h₁ : 2^(e+2) = 2^(e+1) * 2 := pow_succ 2 (e+1)
  have h₂ : 2^(e+1) = 2^e * 2 := pow_succ 2 e
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- Die reduzierte Zahl liegt wieder im passenden Bereich. -/
theorem Axis.reduceBits_lt {e x : ℕ} (s : Axis) (h : x < 2^(e+2)) :
    s.reduceBits x < 2^(e+1) := by
  have hb : (if s.lowBit x then 1 else 0 : ℕ) ≤ 1 := by
    cases s.lowBit x <;> decide
  exact shift_append_lt h hb

end Gruppen2048.Binary.Space
