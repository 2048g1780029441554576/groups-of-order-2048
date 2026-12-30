module

public import Gruppen2048.CubicWideMinimalSlice

/-! Counting ordered pairs in characteristic two. The six changes of basis
preserve the aggregate, including triples with a repeated or zero code. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Support

def square (k : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ x ∈ Finset.range (2^k), ∑ y ∈ Finset.range (2^k), f x y

theorem square_swap (k : ℕ) (f : ℕ → ℕ → ℕ) :
    square k (fun x y => f y x) = square k f := Finset.sum_comm

theorem square_shear (k : ℕ) (f : ℕ → ℕ → ℕ) :
    square k (fun x y => f x (x ^^^ y)) = square k f := by
  refine Finset.sum_congr rfl fun x hx => ?_
  have hi {y : ℕ} (hy : y ∈ Finset.range (2^k)) : x ^^^ y ∈ Finset.range (2^k) :=
    Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp hx) (Finset.mem_range.mp hy))
  refine Finset.sum_bij' (fun y _ => x ^^^ y) (fun y _ => x ^^^ y)
    (fun _ h => hi h) (fun _ h => hi h) ?_ ?_ (fun _ _ => rfl) <;>
    intros <;> simp [← Nat.xor_assoc]

def six (f : ℕ → ℕ → ℕ) (x y : ℕ) :=
  f x y + f y x + f x (x ^^^ y) + f (x ^^^ y) x + f y (x ^^^ y) + f (x ^^^ y) y

theorem square_six (k : ℕ) (f : ℕ → ℕ → ℕ) :
    square k (six f) = 6 * square k f := by
  have ha := square_shear k f
  have hb := (square_shear k fun x y => f y x).trans (square_swap k f)
  have hc := (square_swap k fun x y => f x (x ^^^ y)).trans ha
  have hd := (square_swap k fun x y => f (x ^^^ y) x).trans hb
  have he := square_swap k f
  simp only [square,Nat.xor_comm] at ha hb hc hd he
  simp only [square,six,Finset.sum_add_distrib]
  rw [ha,hb,hc,hd,he]
  omega

def ordered (x y : ℕ) := decide (0 < x) && (decide (x < y) && decide (y < x ^^^ y))

def weight (f : ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  (if ordered x y then 6 * f x y else 0) + (if x = 0 then 3 * f x y else 0)

theorem weight_six (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0)
    (hs : ∀ x y, f x y = f y x) (ht : ∀ x y, f x (x ^^^ y) = f x y) :
    six (weight f) = fun x y => 6 * f x y := by
  funext x y
  have ha : x ^^^ (x ^^^ y) = y := by simp [← Nat.xor_assoc]
  have hb : (x ^^^ y) ^^^ x = y := by rw [Nat.xor_comm,ha]
  have hc : (x ^^^ y) ^^^ y = x := by simp [Nat.xor_assoc]
  have hd : y ^^^ (x ^^^ y) = x := by rw [Nat.xor_comm,hc]
  have he : f y (x ^^^ y) = f x y := by rw [Nat.xor_comm,ht,hs y x]
  simp only [six,weight,ordered,Bool.and_eq_true,decide_eq_true_eq,
    Nat.xor_comm y x,ha,hb,hc,hd,hs (x ^^^ y) x,hs (x ^^^ y) y,he,ht x y,hs y x]
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · simp [hy,hz]
    · simp [hy]; omega
  by_cases hy : y = 0
  · subst y
    simp [hx]; omega
  by_cases heq : x = y
  · subst y
    simp [hx]; omega
  have h0 : x ^^^ y ≠ 0 := fun h => heq (xor_zero_eq h)
  have h1 : x ^^^ y ≠ x := fun h => hy (by rw [← ha,h,Nat.xor_self])
  have h2 : x ^^^ y ≠ y := fun h => hx (by rw [← hc,h,Nat.xor_self])
  simp only [ite_eq_right hx,ite_eq_right hy,ite_eq_right h0,add_zero]
  split_ifs <;> omega

#print axioms weight_six

end Gruppen2048.Binary.Third.Wide.Minimal
