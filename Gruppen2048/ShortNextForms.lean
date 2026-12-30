module
public import Gruppen2048.ShortNextRankFlags
public import Gruppen2048.FifthSymMove

/-! Die Assoziativitätsgleichungen liefern gleichzeitig für alle Wirkungen
lineare Bedingungen auf den zwei Hauptkoordinaten der Relatorwerte. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext Gruppen2048.Fifth.Sym

set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
variable {A : Type} [AddCommGroup A]

def bit (b : Bool) (t : ZMod 2) : ZMod 2 := if b then t else 0
def pick (b : Bool) (x : ℕ) := if b then x else 0

structure Data (O : Op A) (μ ν : A →+ ZMod 2) (i : ℕ) where
  z : ZMod 2 →+ A
  inj : Function.Injective z
  z₁ : ∀ a, μ (z a) = 0
  z₂ : ∀ a, ν (z a) = 0
  sq : ∀ a, a+a = z (bit (i.testBit 6) (μ a))
  mov : ∀ k < 3, ∀ a, O.o k a =
    z (bit (i.testBit (3+k)) (μ a) + bit (i.testBit k) (ν a))
  last : ∀ a, O.o 3 a = 0

variable {O : Op A} {μ ν χ : A →+ ZMod 2} {i J : ℕ}

def dot (χ : A →+ ZMod 2) (J : ℕ) (t : ℕ → A) (r : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range J, bit (r.testBit j) (χ (t j))

private theorem bit_xor (a b : Bool) (x : ZMod 2) :
    bit (a ^^ b) x = bit a x + bit b x := by revert a b x; decide +kernel

theorem dot_xor (χ : A →+ ZMod 2) (J : ℕ) (t : ℕ → A) (a b : ℕ) :
    dot χ J t (a ^^^ b) = dot χ J t a + dot χ J t b := by
  simp only [dot,Nat.testBit_xor,bit_xor,Finset.sum_add_distrib]

@[simp] theorem dot_zero (χ : A →+ ZMod 2) (J : ℕ) (t : ℕ → A) : dot χ J t 0 = 0 := by
  simp [dot,bit]

theorem proj (D : Data O μ ν i) (J : ℕ) (t : ℕ → A) (F : Form) (hχ : ∀ a, χ (D.z a) = 0) :
    χ (Sym.ev O J t F) = dot χ J t F.1.1 := by
  rw [Sym.ev,dot,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Sym.term,map_add,map_nsmul,map_sum]
  have z : ∀ k ∈ Finset.range 4, χ (if F.2.testBit (40*k+j) then O.o k (t j) else 0) = 0 := by
    intro k hk
    have := Finset.mem_range.mp hk
    split
    · by_cases h : k < 3
      · rw [D.mov k h,hχ]
      · rw [show k = 3 by omega,D.last,map_zero]
    · rw [map_zero]
  rw [Finset.sum_eq_zero z,add_zero]
  have key : ∀ a b : Bool, ∀ x : ZMod 2, (lift4 a b).val • x = bit a x := by decide +kernel
  exact key _ _ _

def part (F : Form) (k : ℕ) := (F.2 >>> (40*k)) % (2^40)
def load (F : Form) (i off : ℕ) :=
  pick (i.testBit off) (part F 0) ^^^ pick (i.testBit (off+1)) (part F 1) ^^^
    pick (i.testBit (off+2)) (part F 2)

abbrev Pair := ℕ × ℕ
def high (F : Form) (i : ℕ) : Pair :=
  (pick (i.testBit 6) F.1.2 ^^^ load F i 3,load F i 0)

def Holds (μ ν : A →+ ZMod 2) (J : ℕ) (t : ℕ → A) (p : Pair) : Prop :=
  dot μ J t p.1 + dot ν J t p.2 = 0

private theorem bit_pick (b : Bool) (r j : ℕ) (a : ZMod 2) :
    bit ((pick b r).testBit j) a = bit (r.testBit j) (bit b a) := by
  cases b <;> simp [bit,pick]

private theorem bit_part (F : Form) (k j : ℕ) (hj : j < 40) :
    (part F k).testBit j = F.2.testBit (40*k+j) := by
  rw [part,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hj,Nat.add_comm]

private theorem bit_pair (b : Bool) (x y : ZMod 2) :
    bit b (x+y) = bit b x + bit b y := by cases b <;> simp [bit]

private theorem term_hi (D : Data O μ ν i) (F : Form) (hz : F.1.1 = 0)
    (j : ℕ) (hj : j < 40) (a : A) :
    Sym.term O F j a = D.z (bit ((high F i).1.testBit j) (μ a) +
      bit ((high F i).2.testBit j) (ν a)) := by
  have v : (row F.1 j).val • a = D.z (bit (F.1.2.testBit j) (bit (i.testBit 6) (μ a))) := by
    simp only [row,hz,Nat.zero_testBit]
    cases F.1.2.testBit j
    · change (0 : ℕ) • a = D.z 0
      rw [zero_smul,map_zero]
    · change (2 : ℕ) • a = D.z (bit (i.testBit 6) (μ a))
      rw [two_nsmul,D.sq]
  have w (k : ℕ) (hk : k < 3) :
      (if F.2.testBit (40*k+j) then O.o k a else 0) =
      D.z (bit (F.2.testBit (40*k+j)) (bit (i.testBit (3+k)) (μ a) + bit (i.testBit k) (ν a))) := by
    rw [D.mov k hk]; cases F.2.testBit (40*k+j) <;> simp [bit]
  rw [Sym.term,v,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_zero,zero_add,w 0 (by decide +kernel),
      w 1 (by decide +kernel),w 2 (by decide +kernel),D.last]
  simp only [ite_self,add_zero,← map_add]
  congr 1
  simp only [high,load,Nat.testBit_xor,bit_xor,bit_pick,bit_part F _ j hj,bit_pair]
  abel

theorem high_ok (D : Data O μ ν i) (hJ : J ≤ 40) (t : ℕ → A) (F : Form)
    (hz : F.1.1 = 0) (h : Sym.ev O J t F = 0) : Holds μ ν J t (high F i) := by
  unfold Holds
  apply D.inj
  rw [map_zero,← h]
  unfold dot Sym.ev
  rw [← Finset.sum_add_distrib,map_sum]
  exact Finset.sum_congr rfl fun j hj => (term_hi D F hz j (lt_of_lt_of_le (Finset.mem_range.mp hj) hJ) _).symm

#print axioms high_ok
#print axioms proj
end Gruppen2048.Fifth.ShortNextForms
