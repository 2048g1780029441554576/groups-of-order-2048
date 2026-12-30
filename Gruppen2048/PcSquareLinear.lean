module

public import Gruppen2048.PcPivotWord
public import Gruppen2048.PcHom

/-!
# Lineare Koordinatenwechsel auf elementarabelschen Quotienten

Ist die Multiplikation eines Codes `e` der Länge `d` auf Bitwörtern unterhalb
von `2 ^ d` das bitweise exklusive Oder, so ist der Wechsel zwischen zwei
Markierungen `ys` und `xs` derselben Gruppe eine injektive lineare Abbildung
auf den Koordinaten.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Injektive lineare Abbildung auf den Bitwörtern unterhalb von `2 ^ d`,
wobei die Addition das bitweise exklusive Oder ist. -/
structure QuotLinear (d : ℕ) (f : ℕ → ℕ) : Prop where
  /-- Bitwörter unterhalb von `2 ^ d` bleiben unterhalb von `2 ^ d`. -/
  bound : ∀ i < 2 ^ d, f i < 2 ^ d
  /-- Die Abbildung ist auf diesen Bitwörtern injektiv. -/
  inj : ∀ i < 2 ^ d, ∀ j < 2 ^ d, f i = f j → i = j
  /-- Das Nullwort bleibt fest. -/
  zero : f 0 = 0
  /-- Die Abbildung ist additiv bezüglich des exklusiven Oders. -/
  add : ∀ i < 2 ^ d, ∀ j < 2 ^ d, f (i ^^^ j) = f i ^^^ f j

/-- Zwei Markierungen einer elementarabelschen Gruppe unterscheiden sich um
einen linearen Koordinatenwechsel `f`: Das Wort `i` in `ys` hat denselben Wert
wie das Wort `f i` in `xs`. -/
theorem quotient_linear {H : Type} [Group H] {e : Code} {xs ys : List H} {d : ℕ}
    (hx : Presents e xs) (hy : Presents e ys) (hlen : e.length = d)
    (hm : ∀ i < 2 ^ d, ∀ j < 2 ^ d, mul e i j = i ^^^ j) :
    ∃ f : ℕ → ℕ, QuotLinear d f ∧ ∀ i < 2 ^ d, word xs (f i) = word ys i := by
  subst hlen
  -- Die Relationen beider Präsentationen
  have hrx : Relations e xs := by
    cases hx
    assumption
  have hry : Relations e ys := by
    cases hy
    assumption
  -- Zu jedem Wort in `ys` wird das Normalwort in `xs` gewählt
  have hex : ∀ i : ℕ, ∃ v : ℕ, v < 2 ^ e.length ∧ word xs v = word ys i :=
    fun i => Mark.wordExists hx (word ys i)
  choose f hfb hfw using hex
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Schranke
    intro i _
    exact hfb i
  · -- Injektivität folgt aus der Eindeutigkeit der Normalwörter in `ys`
    intro i hi j hj h
    apply Mark.wordInjective hy hi hj
    calc
      word ys i = word xs (f i) := (hfw i).symm
      _ = word xs (f j) := by rw [h]
      _ = word ys j := hfw j
  · -- Das Nullwort hat in beiden Markierungen den Wert eins
    apply Mark.wordInjective hx (hfb 0) (Nat.two_pow_pos e.length)
    calc
      word xs (f 0) = word ys 0 := hfw 0
      _ = 1 := Mark.wordZeroEq ys
      _ = word xs 0 := (Mark.wordZeroEq xs).symm
  · -- Additivität durch Vergleich der Wortwerte in `xs`
    intro i hi j hj
    apply Mark.wordInjective hx (hfb (i ^^^ j))
      (Nat.xor_lt_two_pow (hfb i) (hfb j))
    calc
      word xs (f (i ^^^ j)) = word ys (i ^^^ j) := hfw (i ^^^ j)
      _ = word ys (mul e i j) := by rw [hm i hi j hj]
      _ = word ys i * word ys j := Relations.word_mul hry i j
      _ = word xs (f i) * word xs (f j) := by rw [hfw i, hfw j]
      _ = word xs (mul e (f i) (f j)) := (Relations.word_mul hrx (f i) (f j)).symm
      _ = word xs (f i ^^^ f j) := by rw [hm (f i) (hfb i) (f j) (hfb j)]
  · -- Verträglichkeit der Wortwerte
    intro i _
    exact hfw i

end Gruppen2048.PC
