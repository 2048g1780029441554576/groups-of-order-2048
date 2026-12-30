module

public import Gruppen2048.LayerRootRowMerge

/-! A zero outer argument eliminates every monomial involving its outer bits.
All such restrictions work for both the seed and the increment columns. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third.Pairing.Fold Third.Support
variable {d e n : ℕ}

def trimCode (m : ℕ) (p : PairCode) : PairCode :=
  (p.1.filter fun t => t.1 &&& m == 0,p.2.filter fun t => t.1 &&& m == 0)

theorem eval_trim {x m : ℕ} (hm : x &&& m = 0) (p : Program) :
    applyProg x (p.filter fun t => t.1 &&& m == 0) = applyProg x p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,v⟩
    rw [List.filter_cons]
    split
    · rw [applyProg,applyProg,ih]
    · next ht =>
      have hh : x &&& a ≠ a := by
        intro he
        apply ht
        change (a &&& m == 0) = true
        rw [← he,Nat.and_comm x,Nat.and_assoc,hm,Nat.and_zero]
        rfl
      rw [ih,applyProg,if_neg hh,Nat.zero_xor]

def clearMask (d e v w : ℕ) :=
  (if v = 0 then 2^d-1 else 0) ||| (if w = 0 then (2^d-1) <<< (d+e) else 0)

theorem arg_clear (d e : ℕ) (x y : RawWord) :
    arg d e x y &&& clearMask d e x.2 y.2 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clearMask,arg,Nat.testBit_land,Nat.testBit_or,Nat.zero_testBit]
  by_cases hv : i < d
  · rw [catBits_low _ _ (by omega),catBits_low _ _ hv]
    split <;> split <;> simp_all [Nat.testBit_shiftLeft,show ¬i ≥ d+e by omega]
  · have hl : (if x.2 = 0 then 2^d-1 else 0).testBit i = false := by
      split <;> simp [Nat.testBit_two_pow_sub_one,hv]
    rw [hl,Bool.false_or]
    split
    · next hw =>
      by_cases hi : i ≥ d+e
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [catBits_high]
        by_cases hj : j < d
        · rw [catBits_low _ _ hj,hw]
          simp
        · simp [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,hj]
      · simp [Nat.testBit_shiftLeft,hi]
    · simp

def Bank.trim (B : Bank n) (m : ℕ) : Bank n :=
  ⟨B.D,trimCode m B.base,fun i => trimCode m (B.col i)⟩

theorem trim_run {m : ℕ} {x y : RawWord} (hm : arg d e x y &&& m = 0) (p : PairCode) :
    runCode d e (trimCode m p) x y = runCode d e p x y :=
  Prod.ext (eval_trim hm p.1) (eval_trim hm p.2)

theorem trim_total {m : ℕ} {x y : RawWord} (hm : arg d e x y &&& m = 0) (t : List ℕ)
    (f : Fin n → PairCode) (u : ℕ) :
    total d e t x y (fun i => trimCode m (f i)) u = total d e t x y f u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [total,total]
    dsimp only
    have he : Fin.tail (fun i => trimCode m (f i)) = fun i => trimCode m (Fin.tail f i) := rfl
    rw [trim_run hm,he,ih (Fin.tail f)]

theorem Bank.trim_at (B : Bank n) (d e u : ℕ) (x y : RawWord) :
    (B.trim (clearMask d e x.2 y.2)).atWord d e u x y = B.atWord d e u x y := by
  have hh := arg_clear d e x y
  exact congrArg₂ (cadd B.D.T) (trim_run hh B.base) (trim_total hh B.D.T B.col u)

def Bank.slim (B : Bank n) (d e : ℕ) : Function2 := fun x y =>
  (B.trim (clearMask d e x.2 y.2)).start d e x y

theorem Bank.start_slim (B : Bank n) (d e : ℕ) : B.start d e = B.slim d e :=
  funext fun x => funext fun y => (trim_run (arg_clear d e x y) B.base).symm

#print axioms Bank.trim_at
#print axioms Bank.start_slim
end Gruppen2048.Binary.Fourth.Layer.Fast
