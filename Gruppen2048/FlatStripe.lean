module

public import Gruppen2048.FlatBits

/-! Eine Menge von Koeffizientenvektoren ist ein einziges Bitfeld.
Elementare Scherungen wirken auf allen Einträgen gleichzeitig. -/

@[expose] public section

namespace Gruppen2048.Flat.Mask

def full (m : ℕ) := (1 <<< (2^m) : ℕ) - 1

@[simp] theorem full_bit (m n : ℕ) :
    (full m).testBit n = decide (n < 2^m) := by
  rw [full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

def stripe : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, i =>
    if i = m then full m <<< (2^m)
    else let v := stripe m i; v ||| (v <<< (2^m))

theorem stripe_bit {i m : ℕ} (hi : i < m) (n : ℕ) :
    (stripe m i).testBit n = (decide (n < 2^m) && n.testBit i) := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [stripe]
    by_cases h : i = m
    · subst i
      rw [ite_eq_left rfl,Nat.testBit_shiftLeft,full_bit]
      by_cases h : n < 2^m
      · simp [Nat.testBit_lt_two_pow h,not_le.mpr h]
      by_cases k : n < 2^(m+1)
      · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) k]
        rw [pow_succ] at k ⊢
        simp [show n ≥ 2^m by omega,show n - 2^m < 2^m by omega,k]
      · rw [pow_succ] at k ⊢
        simp [show ¬ n - 2^m < 2^m by omega,k]
    have hi' : i < m := by omega
    simp only [ite_eq_right h,Nat.testBit_or,Nat.testBit_shiftLeft,ih hi',pow_succ]
    by_cases he : n < 2^m
    · simp [he,not_le.mpr he,show n < 2^m * 2 by omega]
    have hbit : (n-2^m).testBit i = n.testBit i := by
      rw [← Nat.testBit_two_pow_add_gt hi' (n-2^m),Nat.add_sub_of_le (by omega : 2^m ≤ n)]
    simp [he,show n ≥ 2^m by omega,hbit,show n-2^m < 2^m ↔ n < 2^m * 2 by omega]

/-- (i,j) addiert Bit j zu Bit i. Ein j außerhalb der Breite bedeutet die Konstante 1. -/
abbrev Gate := ℕ × ℕ
abbrev Word := List Gate

def flipAt (i x : ℕ) := if x.testBit i then x-2^i else 2^i+x

theorem flip_lt {m i x : ℕ} (hi : i < m) (hx : x < 2^m) : flipAt i x < 2^m := by
  unfold flipAt
  split
  · exact lt_of_le_of_lt (Nat.sub_le _ _) hx
  · rename_i h
    have hu : (2^m-(x+1)).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_succ hx]
      simp [hi,h]
    have := Nat.ge_two_pow_of_testBit hu
    omega

def gate (m : ℕ) (g : Gate) (x : Fin (2^m)) : Fin (2^m) :=
  if hi : g.1 < m then
    if g.2 < m ∧ x.val.testBit g.2 = false then x
    else ⟨flipAt g.1 x.val,flip_lt hi x.isLt⟩
  else x

def mux (mask space yes no : ℕ) := (mask &&& yes) ||| ((space ^^^ mask) &&& no)

theorem mux_bit {m i x : ℕ} (hi : i < m) (hx : x < 2^m) (y z : ℕ) :
    (mux (stripe m i) (full m) y z).testBit x =
      if x.testBit i then y.testBit x else z.testBit x := by
  simp only [mux,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,full_bit,stripe_bit hi,
    decide_eq_true hx,Bool.true_and]
  cases x.testBit i <;> simp

def pull (m : ℕ) (g : Gate) (b : ℕ) :=
  if g.1 < m then
    let v := mux (stripe m g.1) (full m) (b <<< (2^g.1)) (b >>> (2^g.1))
    if g.2 < m then mux (stripe m g.2) (full m) v b else v
  else b

theorem pull_bit {m : ℕ} (x : Fin (2^m)) (g : Gate) (b : ℕ) :
    (pull m g b).testBit x.val = b.testBit (gate m g x).val := by
  by_cases hi : g.1 < m
  · have hf : (mux (stripe m g.1) (full m) (b <<< (2^g.1)) (b >>> (2^g.1))).testBit x.val =
        b.testBit (flipAt g.1 x.val) := by
      rw [mux_bit hi x.isLt,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,flipAt]
      split
      · rename_i h; simp [Nat.ge_two_pow_of_testBit h]
      · rfl
    simp only [pull,gate,ite_eq_left hi,dite_eq_left hi]
    by_cases hj : g.2 < m
    · rw [ite_eq_left hj,mux_bit hj x.isLt,hf]
      cases he : x.val.testBit g.2 <;> simp [he,hj]
    · simp [hj,hf]
  · simp [pull,gate,hi]

def act (m : ℕ) : Word → Fin (2^m) → Fin (2^m)
  | [], x => x
  | g::gs, x => act m gs (gate m g x)

def move (m : ℕ) : Word → ℕ → ℕ
  | [], b => b
  | g::gs, b => pull m g (move m gs b)

theorem move_bit {m : ℕ} (x : Fin (2^m)) (w : Word) (b : ℕ) :
    (move m w b).testBit x.val = b.testBit (act m w x).val := by
  induction w generalizing x with
  | nil => rfl
  | cons g gs ih => rw [move,act,pull_bit,ih]

end Gruppen2048.Flat.Mask
