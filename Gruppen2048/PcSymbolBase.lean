module

public import Gruppen2048.PcExtendBits
public import Gruppen2048.PcBound

/-!
# Symbolische Wörter für zentrale Erweiterungen

Ein symbolisches Wort speichert das alte Normalwort und eine Maske für
den linearen Ausdruck im zentralen Bit. Die Bits der Erweiterung stehen
in derselben Reihenfolge wie bei liftCode.
-/

@[expose] public section

namespace Gruppen2048.PC

def parity (n : ℕ) : Bool :=
  if n = 0 then false else n.testBit 0 ^^ parity (n >>> 1)
termination_by n
decreasing_by rw [shr_one_eq]; omega

@[simp] theorem parity_zero : parity 0 = false := by rw [parity]; rfl

theorem parity_step (n : ℕ) : parity n = (n.testBit 0 ^^ parity (n >>> 1)) := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [parity, ite_eq_right hn]

theorem parity_xor (a b : ℕ) : parity (a ^^^ b) = (parity a ^^ parity b) := by
  by_cases ha : a = 0
  · simp [ha]
  have hs : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) :=
    Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
  rw [parity_step (a ^^^ b), Nat.testBit_xor, hs, parity_xor (a >>> 1) (b >>> 1),
    parity_step a, parity_step b]
  exact (show ∀ x y z w : Bool, (x ^^ y ^^ (z ^^ w)) = (x ^^ z ^^ (y ^^ w)) by decide) _ _ _ _
termination_by a
decreasing_by rw [shr_one_eq]; omega

@[simp] theorem parity_two_pow (i : ℕ) : parity (2 ^ i) = true := by
  induction i with
  | zero => rw [parity_step]; change (true ^^ parity 0) = true; rw [parity_zero]; rfl
  | succ i ih => rw [parity_step, testBit_zero_pow_succ, shr_one_pow_succ, ih]; rfl

theorem parity_unit (i bits : ℕ) : parity (2 ^ i &&& bits) = bits.testBit i := by
  rw [Nat.two_pow_and]
  cases bits.testBit i <;> simp

theorem parity_mask_xor (a b bits : ℕ) :
    parity ((a ^^^ b) &&& bits) = (parity (a &&& bits) ^^ parity (b &&& bits)) := by
  rw [Nat.and_xor_distrib_right, parity_xor]

structure Sym where
  base : ℕ
  mask : ℕ
  deriving DecidableEq, Repr

namespace Sym

def value (a : Sym) (n bits : ℕ) := a.base + 2 ^ n * (parity (a.mask &&& bits)).toNat

def tail (a : Sym) : Sym := ⟨a.base >>> 1, a.mask⟩

def cons (b : Bool) (a : Sym) : Sym := ⟨Nat.bit b a.base, a.mask⟩

theorem value_lt {a : Sym} {n : ℕ} (h : a.base < 2 ^ n) (bits : ℕ) :
    a.value n bits < 2 ^ (n + 1) := by
  rw [value, pow_succ]
  cases parity (a.mask &&& bits) <;> simp only [Bool.toNat_false, Bool.toNat_true,
    Nat.mul_zero, Nat.mul_one] <;> omega

theorem value_cons (b : Bool) (a : Sym) (n bits : ℕ) :
    (cons b a).value (n+1) bits = Nat.bit b (a.value n bits) := by
  simp only [cons, value, bit_eq_add, pow_succ]
  cases parity (a.mask &&& bits) <;> simp only [Bool.toNat_false, Bool.toNat_true,
    Nat.mul_zero, Nat.mul_one] <;> omega

theorem cons_tail (a : Sym) : cons (a.base.testBit 0) a.tail = a := by
  simp [cons, tail]

theorem value_step (a : Sym) (n bits : ℕ) :
    a.value (n+1) bits = Nat.bit (a.base.testBit 0) (a.tail.value n bits) := by
  rw [← value_cons, cons_tail]

theorem value_first (a : Sym) (n bits : ℕ) :
    (a.value (n+1) bits).testBit 0 = a.base.testBit 0 := by
  rw [value_step, testBit_zero_of_bit]

theorem value_tail (a : Sym) (n bits : ℕ) :
    a.value (n+1) bits >>> 1 = a.tail.value n bits := by
  rw [value_step, shr_one_bit]

theorem value_unit (a offset n bits : ℕ) :
    (Sym.mk a (2 ^ offset)).value n bits = Extension.putWord n a (bits >>> offset) := by
  simp only [value, parity_unit, Extension.putWord, Nat.testBit_shiftRight, Nat.add_zero]
  cases bits.testBit offset <;> simp

end Sym

/-- In der Bildliste erhält die erste Spalte das Bit offset. -/
def simages : List ℕ → ℕ → List Sym
  | [], _ => []
  | x :: xs, offset => ⟨x, 2 ^ offset⟩ :: simages xs (offset+1)

@[simp] theorem simages_length (xs : List ℕ) (offset : ℕ) : (simages xs offset).length = xs.length := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih => rw [simages, List.length_cons, ih, List.length_cons]

@[simp] theorem simages_base (xs : List ℕ) (offset : ℕ) : (simages xs offset).map Sym.base = xs := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih => rw [simages, List.map_cons, ih]

theorem simages_value (xs : List ℕ) (offset n bits : ℕ) :
    (simages xs offset).map (fun a => a.value n bits) ++ [2 ^ n] =
      Extension.putImages n xs (bits >>> offset) := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    rw [simages, List.map_cons, List.cons_append, Sym.value_unit, ih, Extension.putImages,
      Nat.shiftRight_add]

/-- Die zusätzliche, zentrale Spalte ist fest. Sie liefert genau die Maske
des einzusetzenden Wortes als Anfangswert. -/
def seval (f : Sym → Sym → Sym) : List Sym → Sym → Sym
  | [], a => ⟨0, a.mask⟩
  | x :: xs, a => if a.base.testBit 0 then f (seval f xs a.tail) x else seval f xs a.tail

/-- Rekursionsschritt ohne die Abkürzungen für zentrale Faktoren. -/
def symStep (r : Row) (offset : ℕ) (f : Sym → Sym → Sym) (a b : Sym) : Sym :=
  let u := if a.base.testBit 0 then seval f (simages r.images (offset+1)) b.tail else b.tail
  let v := f a.tail u
  let w := if a.base.testBit 0 && b.base.testBit 0 then f v ⟨r.sq, 2 ^ offset⟩ else v
  Sym.cons (a.base.testBit 0 ^^ b.base.testBit 0) w

/-- Die Nulltests beziehen sich auf das alte Wort. Für zentrale Faktoren
braucht nur die Maske zum jeweils anderen Faktor addiert zu werden. -/
def smul : Code → ℕ → Sym → Sym → Sym
  | [], _, a, b => ⟨0, a.mask ^^^ b.mask⟩
  | r :: rs, offset, a, b =>
    if a.base = 0 then ⟨b.base, a.mask ^^^ b.mask⟩
    else if b.base = 0 then ⟨a.base, a.mask ^^^ b.mask⟩
    else symStep r offset (smul rs (offset + (rs.length + 1))) a b

end Gruppen2048.PC
