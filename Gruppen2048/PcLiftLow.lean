module

public import Gruppen2048.PcExtendBits

/-!
# Niedrige Bits der Erweiterungskodierung

`liftCode rs` liest nur die untersten `liftSize rs` Bits der Eingabe.
Daher dürfen mehrere Masken in einer einzigen natürlichen Zahl liegen:
Höhere Bits ändern den angehobenen Code nicht.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Stimmen zwei Zahlen auf den ersten `k + m` Bits überein, so stimmen sie
nach dem Verschieben um `k` noch auf den ersten `m` Bits überein. -/
theorem testBit_shift_congr {a b k m : ℕ}
    (h : ∀ i < k + m, a.testBit i = b.testBit i) :
    ∀ i < m, (a >>> k).testBit i = (b >>> k).testBit i := by
  intro i hi
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  exact h (k + i) (by omega)

namespace Extension

/-- `putWord` hängt nur vom niedrigsten Bit ab. -/
theorem putWord_congr (n w : ℕ) {a b : ℕ} (h : a.testBit 0 = b.testBit 0) :
    putWord n w a = putWord n w b := by
  unfold putWord
  rw [h]

/-- `putImages` liest genau ein Bit pro Listeneintrag. -/
theorem putImages_congr (n : ℕ) (ws : List ℕ) {a b : ℕ}
    (h : ∀ i < ws.length, a.testBit i = b.testBit i) :
    putImages n ws a = putImages n ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons w ws ih =>
    have hl : (w :: ws).length = ws.length + 1 := List.length_cons
    have h0 : putWord n w a = putWord n w b :=
      putWord_congr n w (h 0 (by omega))
    have ht : putImages n ws (a >>> 1) = putImages n ws (b >>> 1) :=
      ih (testBit_shift_congr (a := a) (b := b) (k := 1) (m := ws.length)
        (fun i hi => h i (by omega)))
    simp only [putImages, h0, ht]

/-- `putRow` liest das Quadratbit und ein Bit pro Konjugationsbild. -/
theorem putRow_congr (n : ℕ) (r : Row) {a b : ℕ}
    (h : ∀ i < r.images.length + 1, a.testBit i = b.testBit i) :
    putRow n r a = putRow n r b := by
  have h0 : putWord n r.sq a = putWord n r.sq b :=
    putWord_congr n r.sq (h 0 (by omega))
  have ht : putImages n r.images (a >>> 1) = putImages n r.images (b >>> 1) :=
    putImages_congr n r.images
      (testBit_shift_congr (a := a) (b := b) (k := 1) (m := r.images.length)
        (fun i hi => h i (by omega)))
  simp only [putRow, h0, ht]

end Extension

open Extension

/-- `liftCode rs` hängt nur von den ersten `liftSize rs` Bits ab. -/
theorem liftCode_congr (rs : Code) {a b : ℕ}
    (h : ∀ i < liftSize rs, a.testBit i = b.testBit i) :
    liftCode rs a = liftCode rs b := by
  induction rs generalizing a b with
  | nil => rfl
  | cons r rs ih =>
    have hs : liftSize (r :: rs) = liftSize rs + (r.images.length + 1) := rfl
    have h0 : putRow rs.length r a = putRow rs.length r b :=
      putRow_congr rs.length r (fun i hi => h i (by omega))
    have ht : liftCode rs (a >>> (r.images.length + 1)) =
        liftCode rs (b >>> (r.images.length + 1)) :=
      ih (testBit_shift_congr (a := a) (b := b) (k := r.images.length + 1)
        (m := liftSize rs) (fun i hi => h i (by omega)))
    simp only [liftCode, h0, ht]

/-- Das Abschneiden der höheren Bits ändert den angehobenen Code nicht. -/
theorem liftCode_low (rs : Code) (a : ℕ) :
    liftCode rs (a % 2 ^ liftSize rs) = liftCode rs a := by
  apply liftCode_congr
  intro i hi
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

/-- Kongruente Eingaben modulo `2 ^ liftSize rs` liefern denselben Code. -/
theorem liftCode_eq_of_mod_eq (rs : Code) {a b : ℕ}
    (h : a % 2 ^ liftSize rs = b % 2 ^ liftSize rs) :
    liftCode rs a = liftCode rs b := by
  rw [← liftCode_low rs a, h, liftCode_low rs b]

/-- Eine oberhalb von `liftSize rs` angehängte Maske `b` stört nicht. -/
theorem liftCode_add_mul (rs : Code) (a b : ℕ) :
    liftCode rs (a + 2 ^ liftSize rs * b) = liftCode rs a :=
  liftCode_eq_of_mod_eq rs (Nat.add_mul_mod_self_left a (2 ^ liftSize rs) b)

end Gruppen2048.PC
