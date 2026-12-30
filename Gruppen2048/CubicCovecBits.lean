module

public import Gruppen2048.CubicBlockBits

/-!
# Linearformen als Bitvektoren

Die Kennzahl `covecCode l` einer Linearform liegt unterhalb von 2^d, und
ihre Bits sind die Werte der Form auf den Einheitsvektoren. Die Addition
von Linearformen wird dabei zum bitweisen XOR, die Koordinatenformen werden
zu Zweierpotenzen. Insgesamt entsteht eine Bijektion zwischen den
Linearformen und den Zahlen unterhalb von 2^d.

Vorausgesetzt ist, dass `covecCode`, `covecCode_bit` und `covecCode_inj`
über den Import von `CubicBlockBits` sichtbar sind. Andernfalls ist das
Modul, das `covecCode` definiert, zusätzlich zu importieren.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m d : ℕ}

/-- Ein Skalar wird aus dem Bit seines Vergleichs mit eins zurückgewonnen. -/
theorem covec_scalar_bit (c : F) :
    (if decide (c = 1) = true then (1 : F) else 0) = c := by
  rcases scalar_cases c with rfl | rfl <;> decide

/-- Die Kennzahl einer Linearform liegt unterhalb von 2^d. -/
theorem covec_bound (l : Covec d) : covecCode l < 2^d := by
  have h : covecCode l < 2^(List.range d).length := pack_bound _ _
  rwa [List.length_range] at h

/-- Die Bits der Kennzahl sind die Werte auf den Einheitsvektoren. -/
theorem covec_unpack (l : Covec d) (i : Fin d) :
    unpack d (covecCode l) i = l (unit i) := by
  have h : unpack d (covecCode l) i =
      if (covecCode l).testBit i.val then (1 : F) else 0 := rfl
  rw [h, covecCode_bit]
  exact covec_scalar_bit _

/-- Die Addition von Linearformen ist das bitweise XOR der Kennzahlen. -/
theorem covec_add (l b : Covec d) :
    covecCode (l + b) = covecCode l ^^^ covecCode b := by
  apply unpack_inj (k := d) (covec_bound _)
    (Nat.xor_lt_two_pow (covec_bound l) (covec_bound b))
  funext i
  have hs : (l + b) (unit i) = l (unit i) + b (unit i) :=
    LinearMap.add_apply _ _ _
  have hx : unpack d (covecCode l ^^^ covecCode b) i =
      l (unit i) + b (unit i) := by
    rw [unpack_xor, Pi.add_apply, covec_unpack, covec_unpack]
  exact (covec_unpack (l + b) i).trans (hs.trans hx.symm)

/-- Die Nullform hat die Kennzahl null. -/
theorem covec_zero (d : ℕ) : covecCode (0 : Covec d) = 0 := by
  apply unpack_inj (k := d) (covec_bound _) (Nat.two_pow_pos d)
  rw [unpack_zero]
  funext i
  have hz : (0 : Covec d) (unit i) = 0 := LinearMap.zero_apply _
  exact (covec_unpack (0 : Covec d) i).trans hz

/-- Die Koordinatenform zum Index i hat als Kennzahl die Zweierpotenz 2^i. -/
theorem covec_coord (i : Fin d) : covecCode (coordForm i) = 2^i.val := by
  apply unpack_inj (k := d) (covec_bound _)
    (Nat.pow_lt_pow_right (by decide) i.isLt)
  funext j
  have hl : coordForm i (unit j) = (if j = i then (1 : F) else 0) := rfl
  have hr : unpack d (2^i.val) j =
      if Nat.testBit (2^i.val) j.val then (1 : F) else 0 := rfl
  rw [covec_unpack, hl, hr, Nat.testBit_two_pow]
  by_cases h : j = i
  · subst h
    simp
  · have hv : ¬ i.val = j.val := fun he => h (Fin.ext he.symm)
    simp [h, hv]

/-- Die Linearform mit vorgegebenen Werten auf den Einheitsvektoren. -/
noncomputable def covecOfVec (c : Vec d) : Covec d :=
  ∑ i : Fin d, c i • coordForm i

/-- Die Summe der Koordinatenformen nimmt die vorgegebenen Werte an. -/
theorem covecOfVec_unit (c : Vec d) (j : Fin d) :
    covecOfVec c (unit j) = c j := by
  have hterm (i : Fin d) : (c i • coordForm i : Covec d) (unit j) =
      if j = i then c i else 0 := by
    have h1 : (c i • coordForm i : Covec d) (unit j) =
        c i * (if j = i then (1 : F) else 0) := rfl
    rw [h1]
    by_cases h : j = i <;> simp [h]
  calc
    covecOfVec c (unit j) =
        ∑ i : Fin d, (c i • coordForm i : Covec d) (unit j) := by
      rw [covecOfVec, LinearMap.sum_apply]
    _ = ∑ i : Fin d, (if j = i then c i else 0) :=
      Finset.sum_congr rfl fun i _ => hterm i
    _ = c j := by simp

/-- Jede Zahl unterhalb von 2^d ist die Kennzahl der Form zu ihren Bits. -/
theorem covecCode_ofVec {n : ℕ} (hn : n < 2^d) :
    covecCode (covecOfVec (unpack d n)) = n :=
  unpack_inj (k := d) (covec_bound _) hn
    (funext fun i => (covec_unpack _ i).trans (covecOfVec_unit _ i))

/-- Eine Linearform wird aus den Bits ihrer Kennzahl zurückgewonnen. -/
theorem covecOfVec_code (l : Covec d) :
    covecOfVec (unpack d (covecCode l)) = l :=
  covecCode_inj (covecCode_ofVec (covec_bound l))

/-- Linearformen entsprechen genau den Zahlen unterhalb von 2^d. -/
noncomputable def covecEquiv (d : ℕ) : Covec d ≃ Fin (2^d) where
  toFun l := ⟨covecCode l, covec_bound l⟩
  invFun u := covecOfVec (unpack d u.val)
  left_inv l := covecOfVec_code l
  right_inv u := Fin.ext (covecCode_ofVec u.isLt)

/-- Der Index einer Linearform ist ihre Kennzahl. -/
theorem covecEquiv_val (l : Covec d) : (covecEquiv d l).val = covecCode l := rfl

/-- Die Linearform zum Index u hat die Kennzahl u. -/
theorem covecEquiv_symm_code (u : Fin (2^d)) :
    covecCode ((covecEquiv d).symm u) = u.val :=
  covecCode_ofVec u.isLt

/-- Die Werte der Linearform zum Index u sind die Bits von u. -/
theorem covecEquiv_symm_unit (u : Fin (2^d)) (i : Fin d) :
    (covecEquiv d).symm u (unit i) = unpack d u.val i :=
  covecOfVec_unit (unpack d u.val) i

end Gruppen2048.Binary.Third.Pairing
