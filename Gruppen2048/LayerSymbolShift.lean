module

public import Gruppen2048.LayerSymbolBank

/-! Polynomielle Generatorbilder und die Korrektur der oberen Abbildung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


theorem bil_add (cs : List (List ℕ)) (v : ℕ) : AdditiveX (bil2 cs v) := by
  intro a b
  induction cs generalizing v with
  | nil => simp [bil2,applyBits]
  | cons c cs ih =>
    simp only [bil2,List.map_cons,applyBits] at *
    rw [bits_add c]
    rw [ih]
    split
    · rw [Nat.xor_assoc,Nat.xor_assoc,← Nat.xor_assoc (applyBits c b),Nat.xor_comm (applyBits c b),Nat.xor_assoc]
    · simp

structure Motion (d e : ℕ) where
  a : Fin d → Program
  l : Bits e → PairCode
  u : Extra
  q : Program

namespace Motion

variable (b : Motion d e) (M : Mat) (D : Deck)

def concrete (h x : ℕ) : Shift :=
  ⟨List.ofFn (fun i => applyProg x (b.a i)),List.ofFn (fun i => read x (b.l i)),
    List.ofFn (fun i : Bits h => applyProg i.val (coeff x b.u)),applyProg x b.q⟩

def img (i : Fin d) : HWord := (b.a i,M.P[i.val]!)
def lw (v : ℕ) := b.l ⟨v % 2^e,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def correction (h : ℕ) (v : Program) := injectAt (bounded h v) b.u
def lift (h : ℕ) (p : PairCode) : PairCode :=
  (lmap (applyBits M.Z) p.1,lmap (applyBits M.U) p.2 ++ b.correction h p.1)
def action (i : Fin d) (p : PairCode) : PairCode := ([],lmap (bil2 D.C M.P[i.val]!) p.1)

def checkLift (h : ℕ) : Bool := decide (
  same (b.correction h (lit 0)) [] = true ∧ ∀ x y : Bits h,
    same (lit (applyBits M.U (applyBits D.T (x.val &&& y.val))) ++
      b.correction h (lit (x.val ^^^ y.val)))
      (b.correction h (lit x.val) ++ b.correction h (lit y.val) ++
        lit (applyBits D.T (applyBits M.Z x.val &&& applyBits M.Z y.val))) = true)

variable (x : ℕ)

theorem readAt {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (j : Fin n) :
    (List.ofFn f)[j.val]! = f j := by
  rw [getElem!_pos _ _ (by simpa using j.isLt),List.getElem_ofFn]

theorem eval_img (i : Fin d) :
    readW x (b.img M i) = (b.concrete h x).x M i := by
  simp only [readW,img,concrete,Shift.x,readAt]

theorem eval_lw (v : ℕ) :
    read x (b.lw v) = (b.concrete h x).lW e v := by
  exact (readAt (fun i => read x (b.l i)) ⟨v % 2^e,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).symm

@[simp] theorem eval_correction (h : ℕ) (v : Program) :
    applyProg x (b.correction h v) = (b.concrete h x).z h (applyProg x v) := by
  rw [correction,eval_inject,eval_bounded]
  exact (readAt (fun i : Bits h => applyProg i.val (coeff x b.u))
    ⟨_ % 2^h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).symm

@[simp] theorem eval_lift (h : ℕ) (p : PairCode) :
    read x (b.lift M h p) = (b.concrete h x).lift M h (read x p) := by
  simp [read,lift,Shift.lift]

@[simp] theorem eval_action (i : Fin d) (p : PairCode) :
    read x (action M D i p) = Shift.act M D i (read x p) := by
  exact Prod.ext rfl (eval_map x (bil_add _ _) _)

theorem lift_ok (ht : b.checkLift M D h = true) :
    (b.concrete h x).liftTest M D h = true := by
  obtain ⟨hz,he⟩ := of_decide_eq_true ht
  apply decide_eq_true
  constructor
  · have hh := same_ok x hz
    rw [eval_correction,eval_lit] at hh
    exact hh
  · intro i j
    have hh := same_ok x (he i j)
    simp only [eval_append,eval_lit,eval_correction] at hh
    exact hh

#print axioms lift_ok
end Motion
end Gruppen2048.Binary.Fourth.Layer.Symbol
