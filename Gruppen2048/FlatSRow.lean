module
public import Gruppen2048.FlatSReduce

/-! Die 16 Marken nach dem Kernwechsel. Die ersten drei haben eine
feste Koordinate ohne Translation, die nächsten sieben erlauben den
linearen Zusatz. Bei zwei festen Koordinaten gibt es zwei Fälle mit
beiden Zusätzen und vier mit nur dem gemischten Zusatz. -/
@[expose] public section
namespace Gruppen2048.Flat.S

abbrev Row := Fin 16
namespace Row

def atI (c : Row) : I :=
  match c.val with
  | 0 | 3 | 5 | 10 | 12 => 0
  | 1 | 4 | 6 | 11 | 13 => 2
  | 9 => 3
  | _ => 1

def two (c : Row) := decide (10 ≤ c.val)
def lin (c : Row) := decide (3 ≤ c.val ∧ c.val < 12)
def mix (c : Row) := two c

def p (c : Row) : U :=
  match c.val with
  | 2 | 3 | 4 | 14 | 15 => 5
  | 5 | 6 | 8 | 9 => 3
  | 10 | 11 => 4
  | _ => 1

def q (c : Row) : U :=
  match c.val with
  | 10 | 11 => 1
  | 12 | 13 => 2
  | 14 => 4
  | 15 => 6
  | _ => 0

def tag (c : Row) (x y : Bool) : U := add (if x then p c else 0) (if y then q c else 0)
def u0 (c : Row) (a : U) : Bool := (a == p c) || (a == add (p c) (q c))
def u1 (c : Row) (a : U) : Bool := two c && ((a == q c) || (a == add (p c) (q c)))
def has (c : Row) (a : U) := tag c (u0 c a) (u1 c a) == a

def allowed (c : Row) (i : I) := (i == atI c) ||
  ((i == 3) && ((c == 2) || (c == 7) || (c == 14) || (c == 15)))

def offset (c : Row) (i : I) (a : U) := (i != atI c) && Q a

def delta (c : Row) (x y : Bool) (a : U) :=
  (x && u0 c a) ^^ (y && u0 c a && u1 c a)

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem basic : ∀ c x y, u0 c (tag c x y) = x ∧ u1 c (tag c x y) = (two c && y) ∧
    has c (tag c x y) = true := by decide +kernel
theorem tags : ∀ c, tag c false false = 0 ∧
    (∀ x y u v, tag c (x ^^ u) (y ^^ v) = add (tag c x y) (tag c u v)) ∧
    (∃ j, ∀ x y, ok (atI c) j (tag c x y) = true) ∧
    (∃ x y, B (tag c x y) = true) := by decide +kernel

theorem unique : ∀ c b, allowed c (atI b) = true →
    (∀ a, has c a = has b a) → c = b := by decide +kernel

theorem normalize : ∀ c i, allowed c i = true →
    ∃ m, has c (Y m) = true ∧ dest i m = atI c := by decide +kernel

theorem toggle : ∀ c x y, (x = true → lin c = true) → (y = true → mix c = true) →
    ¬(x = true ∧ y = true) →
    ∃ m, has c (Y m) = true ∧ dest (atI c) m = atI c ∧
      ∀ a, has c a = true → sh (atI c) m a = delta c x y a := by decide +kernel

def valid (i : I) (w : Fin 256) : Prop :=
  let f := fun a : U => w.val.testBit a.val
  f 0 = true ∧ (∃ j, ∀ a, f a = true → ok i j a = true) ∧
    (∃ a, f a = true ∧ B a = true) ∧
    ∀ a b, f a = true → f b = true → f (add a b) = true
instance (i w) : Decidable (valid i w) := by unfold valid; dsimp only; infer_instance

theorem cover : ∀ i w, valid i w → ∃ c, allowed c i = true ∧
    ∀ a : U, w.val.testBit a.val = has c a := by decide +kernel

def word (f : U → Bool) : Fin 256 :=
  ⟨((f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+8*(f 3).toNat+
    16*(f 4).toNat+32*(f 5).toNat+64*(f 6).toNat+128*(f 7).toNat)%256,by omega⟩

theorem bit_word (f : U → Bool) (a : U) : (word f).val.testBit a.val = f a := by
  fin_cases a <;> simp only [Fin.reduceFinMk,word] <;>
    generalize f 0 = v0 <;> generalize f 1 = v1 <;> generalize f 2 = v2 <;>
    generalize f 3 = v3 <;> generalize f 4 = v4 <;> generalize f 5 = v5 <;>
    generalize f 6 = v6 <;> generalize f 7 = v7
  all_goals revert v0 v1 v2 v3 v4 v5 v6 v7; decide +kernel

end Row
end Gruppen2048.Flat.S
