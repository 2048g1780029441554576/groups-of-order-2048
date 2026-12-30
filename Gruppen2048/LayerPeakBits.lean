module

public import Gruppen2048.LayerSymbolGate

/-! Alle Belegungen eines Monoms als Bits eines natürlichen Wortes. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Peak
open Fast Symbol Third Third.Support Third.Pairing.Fold
variable {d e n h : ℕ}


def ones (n : ℕ) := 2^(2^n) - 1
theorem oneBit {x : ℕ} (hx : x < 2^n) : (ones n).testBit x = true := by
  simp [ones,Nat.testBit_two_pow_sub_one,hx]

def stripe (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if i = t then ones t <<< 2^t else
      let v := stripe i t &&& ones t
      v ||| (v <<< 2^t)

theorem stripeBit (i : ℕ) {x : ℕ} (hx : x < 2^n) : (stripe i n).testBit x = x.testBit i := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this,stripe]
  | succ t ih =>
    rw [pow_succ] at hx
    rw [stripe]
    by_cases h : x < 2^t
    · have h' : ¬ x ≥ 2^t := by omega
      split
      · next he => subst i; rw [Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow h]; simp [h']
      · rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_land,oneBit h,ih h]
        simp [h']
    · have hy : x - 2^t < 2^t := by omega
      have hh : x ≥ 2^t := by omega
      split
      · next he =>
        subst i
        rw [Nat.testBit_shiftLeft,oneBit hy,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh
          (by rw [pow_succ]; exact hx)]
        simp [hh]
      · next he =>
        rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_land,Nat.testBit_land,oneBit hy,ih hy]
        have hn : (ones t).testBit x = false := by simp [ones,h]
        simp only [hn,hh,decide_true,Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or]
        rcases lt_or_gt_of_ne he with hl|hl
        · simpa only [Nat.add_sub_of_le hh] using (Nat.testBit_two_pow_add_gt hl (x-2^t)).symm
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hl.le)),
            Nat.testBit_lt_two_pow (show x < 2^i by
              exact lt_of_lt_of_le (show x < 2^(t+1) by rw [pow_succ]; exact hx)
                (Nat.pow_le_pow_right (by decide) hl))]

def mon (u : ℕ) (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => u
  | s+1,a => if a = 0 then u else (v a.log2) &&& mon u v s (a - 2^a.log2)

theorem mon_ok {x y u : ℕ} {v : ℕ → ℕ} (hu : u.testBit x = true)
    (hv : ∀ i, (v i).testBit x = y.testBit i) (s a : ℕ) (ha : a ≤ s) :
    (mon u v s a).testBit x = true ↔ y &&& a = a := by
  induction s generalizing a with
  | zero => have : a = 0 := by omega
            simp [mon,this,hu]
  | succ s ih =>
    rw [mon]
    split
    · next hz => simp [hz,hu]
    · next hn =>
      have h := Nat.log2_self_le hn
      have hh := Nat.lt_log2_self (n:=a)
      rw [pow_succ] at hh
      have hp := Nat.two_pow_pos a.log2
      have hm : a-2^a.log2 < 2^a.log2 := by omega
      have he : 2^a.log2 ||| (a-2^a.log2) = a := by
        simpa [Nat.add_sub_of_le h] using (Nat.two_pow_add_eq_or_of_lt hm 1).symm
      rw [Nat.testBit_land,Bool.and_eq_true,hv,ih _ (by omega)]
      have hh' := land_or y (2^a.log2) (a-2^a.log2)
      rwa [he,land_pow,iff_comm] at hh'

def val (x : ℕ) : Program → ℕ
  | [] => 0
  | (s,v)::p => (if s.testBit x then v else 0) ^^^ val x p

def plane (i : ℕ) : Program → ℕ
  | [] => 0
  | (s,v)::p => if v.testBit i then s ^^^ plane i p else plane i p

@[simp] theorem plane_ok (x i : ℕ) (p : Program) :
    (plane i p).testBit x = (val x p).testBit i := by
  induction p with
  | nil => simp [plane,val]
  | cons z p ih =>
    rcases z with ⟨s,v⟩
    rw [plane,val,Nat.testBit_xor]
    cases hv : v.testBit i <;> cases hs : s.testBit x <;> simp [hv,hs,Nat.testBit_xor,ih]

def expand (n : ℕ) (v : ℕ → ℕ) : Program → Program
  | [] => []
  | (a,w)::p => (mon (ones n) v a a,w)::expand n v p

def table (n : ℕ) := expand n (fun i => stripe i n)

theorem expand_ok {v : ℕ → ℕ} {x y : ℕ} (hx : x < 2^n)
    (hv : ∀ i, (v i).testBit x = y.testBit i) (p : Program) :
    val x (expand n v p) = applyProg y p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rw [expand,val,ih,applyProg]
    simp only [mon_ok (oneBit hx) hv _ _ le_rfl]

theorem table_ok {x : ℕ} (hx : x < 2^n) (p : Program) :
    val x (table n p) = applyProg x p := expand_ok hx (fun i => stripeBit i hx) p

#print axioms table_ok
end Gruppen2048.Binary.Fourth.Layer.Peak
