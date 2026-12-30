module

public import Gruppen2048.LayerMotionLayout

/-! Bitweise Auswertung der quadratischen Codes nach der Spaltenpermutation. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Pairing.Fold Eval

variable {m n l : ℕ}

theorem unpack_eq (m x y : ℕ) :
    unpack m x = unpack m y ↔ x % 2^m = y % 2^m := by
  constructor
  · intro h
    simpa only [num_unpack] using congrArg num h
  · intro h
    have hu (z) : unpack m (z % 2^m) = unpack m z := by
      funext i; simp [unpack,Nat.testBit_mod_two_pow,i.isLt]
    exact (hu x).symm.trans ((congrArg (unpack m) h).trans (hu y))

theorem zeros (m x : ℕ) : unpack m x = 0 ↔ x % 2^m = 0 := by
  simpa only [unpack_zero,Nat.zero_mod] using unpack_eq m x 0

def quad : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | t::ts, x => (if x.testBit 0 then applyBits t (x >>> 1) else 0) ^^^ quad ts (x >>> 1)

theorem read_matrix (m : ℕ) (ts : List ℕ) (hl : ts.length = n) (x : ℕ) :
    matrix m n ts (unpack n x) = unpack m (applyBits ts x) := by
  subst n
  rw [unpack_applyBits rfl]
  change (∑ i : Fin ts.length, unpack ts.length x i • col m ts i.val) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [col_at,getElem!_pos ts i.val i.isLt]

theorem read_quad (ts : List (List ℕ)) (hs : shape m ts n = true) (x : ℕ) :
    quadratic m ts n (unpack n x) = unpack m (quad ts x) := by
  induction ts generalizing n x with
  | nil => simp [quadratic,quad]
  | cons t ts ih =>
    cases n with
    | zero => simp [shape] at hs
    | succ n =>
      simp only [shape,Bool.and_eq_true,beq_iff_eq] at hs
      have h : Fin.tail (unpack (n+1) x) = unpack n (x >>> 1) := by
        funext i; simp [Fin.tail,unpack,Nat.testBit_shiftRight,Nat.add_comm]
      rw [quadratic,quad,h,ih hs.2,read_matrix m t hs.1.1,unpack_xor]
      have h0 : unpack (n+1) x 0 = if x.testBit 0 then 1 else 0 := rfl
      rw [h0]
      split <;> simp only [zero_smul,one_smul,unpack_zero]

def holds (c : Code) (x : ℕ) : Bool :=
  decide ((applyBits c.cols x ^^^ quad c.rows x) % 2^c.m = c.b % 2^c.m)

theorem read_code (c : Code) (hs : shape c.m c.rows c.cols.length = true) (x : ℕ) :
    Holds c (unpack c.cols.length x) ↔ holds c x = true := by
  rw [Holds,eval,read_matrix _ _ rfl,read_quad _ hs,← unpack_xor,unpack_eq,holds,decide_eq_true_eq]

theorem ordering (ts : List ℕ) (he : m = n+l) (ht : GoodMatrix m ts) :
    ∃ o : Vec m ≃ Vec n × Vec l, ∀ x y,
      o.symm (unpack n x,unpack l y) = unpack m (applyBits ts (catBits n x y)) := by
  subst m
  obtain ⟨f,hf⟩ := exists_basis ht
  refine ⟨(f.symm.toEquiv.trans (unpairBits n l)),fun x y => ?_⟩
  rw [hf.apply]
  apply congrArg f
  change Fin.append (unpack n x) (unpack l y) = _
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact (congrArg (fun z => if z then (1 : F) else 0) (catBits_low x y i.isLt)).symm
  | right i =>
    rw [Fin.append_right]
    exact (congrArg (fun z => if z then (1 : F) else 0) (catBits_high n x y i.val)).symm

#print axioms ordering
#print axioms read_code

end Gruppen2048.Binary.Fourth.Layer.Fast
