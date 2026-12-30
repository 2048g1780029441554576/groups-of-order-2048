module

public import Gruppen2048.FifthRank
public import Gruppen2048.FifthPc
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

/-! Symbolisches Rechnen in einer Erweiterung mit unbekannten Relatorwerten.
Eine Form (a,b) steht für Σ_j a_j t_j + b_j δ(t_j) mit a_j in ℤ/4 und b_j in ℤ/2;
δ beschreibt den unipotenten Teil der Wirkung auf dem Kern. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC

abbrev Form := (ℕ × ℕ) × ℕ

def fplus (F G : Form) : Form := (plus F.1 G.1,F.2 ^^^ G.2)
def fneg (F : Form) : Form := ((F.1.1,F.1.2 ^^^ F.1.1),F.2)
/-- Wirkung mit den Schaltern c (Vorzeichen) und h (1+δ). -/
def fact (g : Bool × Bool) (F : Form) : Form :=
  let H : Form := if g.2 then (F.1,F.2 ^^^ F.1.1) else F
  if g.1 then fneg H else H
def one (j : ℕ) : Form := ((2^j,0),0)

/-- Koeffizientengruppe mit δ² = 0, 2δ = 0, 4 = 0. -/
class Coef (A : Type) [AddCommGroup A] where
  δ : A →+ A
  sq : ∀ a, δ (δ a) = 0
  two : ∀ a, δ a + δ a = 0
  four : ∀ a : A, 4 • a = 0

variable {A : Type} [AddCommGroup A] [Coef A]
open Coef

def term (F : Form) (j : ℕ) (a : A) : A :=
  (row F.1 j).val • a + if F.2.testBit j then δ a else 0

def ev (J : ℕ) (t : ℕ → A) (F : Form) : A := ∑ j ∈ Finset.range J, term F j (t j)

theorem val_smul_add (x y : ZMod 4) (a : A) : (x+y).val • a = x.val • a + y.val • a := by
  rw [ZMod.val_add,← add_smul]
  conv_rhs => rw [← Nat.div_add_mod (x.val+y.val) 4,add_smul,mul_comm,mul_smul,four,smul_zero,zero_add]

theorem term_plus (F G : Form) (j : ℕ) (a : A) :
    term (fplus F G) j a = term F j a + term G j a := by
  simp only [term,fplus,row_plus,Pi.add_apply,val_smul_add,Nat.testBit_xor]
  have := two a
  cases F.2.testBit j <;> cases G.2.testBit j <;> simp <;> try abel
  rw [show (2 : ℤ) • δ a = 0 from (two_zsmul _).trans this,add_zero]

theorem term_neg (F : Form) (j : ℕ) (a : A) : term (fneg F) j a = - term F j a := by
  have hd : -δ a = δ a := neg_eq_of_add_eq_zero_left (two a)
  have h4 := four a
  simp only [term,fneg,row,Nat.testBit_xor,neg_add]
  congr 1
  · cases F.1.1.testBit j <;> cases F.1.2.testBit j
    · simp [lift4]
    · change 2 • a = -(2 • a)
      rw [eq_neg_iff_add_eq_zero,← add_smul]; exact h4
    · change 3 • a = -(1 • a)
      rw [eq_neg_iff_add_eq_zero,← add_smul]; exact h4
    · change 1 • a = -(3 • a)
      rw [eq_neg_iff_add_eq_zero,← add_smul]; exact h4
  · by_cases h : F.2.testBit j = true <;> simp [h,hd]

/-- Wirkung auf dem Kern zu denselben Schaltern. -/
def actA (g : Bool × Bool) : A →+ A :=
  let H : A →+ A := if g.2 then AddMonoidHom.id A + δ else AddMonoidHom.id A
  if g.1 then -H else H

theorem term_act (g : Bool × Bool) (F : Form) (j : ℕ) (a : A) :
    term (fact g F) j a = actA g (term F j a) := by
  have key : term ((F.1,F.2 ^^^ F.1.1) : Form) j a = term F j a + δ (term F j a) := by
    have h2 := two a
    simp only [term,row,Nat.testBit_xor,map_add,map_nsmul]
    have e : δ (if F.2.testBit j then δ a else 0) = 0 := by split <;> simp [Coef.sq]
    rw [e,add_zero]
    cases F.1.1.testBit j <;> cases F.1.2.testBit j <;> cases F.2.testBit j
    · simp [lift4]
    · simp [lift4]
    · change 2 • a + 0 = 2 • a + 0 + 2 • δ a; rw [two_nsmul (δ a),h2]; simp
    · change 2 • a + δ a = 2 • a + δ a + 2 • δ a; rw [two_nsmul (δ a),h2,add_zero]
    · change 1 • a + δ a = 1 • a + 0 + 1 • δ a; simp
    · change 1 • a + 0 = 1 • a + δ a + 1 • δ a; rw [one_smul,one_smul,add_assoc,h2]
    · change 3 • a + δ a = 3 • a + 0 + 3 • δ a
      rw [succ_nsmul (δ a) 2,two_nsmul (δ a),h2,zero_add,add_zero]
    · change 3 • a + 0 = 3 • a + δ a + 3 • δ a
      rw [succ_nsmul (δ a) 2,two_nsmul (δ a),h2,zero_add,add_assoc,h2]
  obtain ⟨c,h⟩ := g
  cases c <;> cases h
  · rfl
  · exact key
  · exact term_neg F j a
  · exact (term_neg _ j a).trans (congrArg Neg.neg key)

variable (J : ℕ) (t : ℕ → A)

theorem ev_plus (F G : Form) : ev J t (fplus F G) = ev J t F + ev J t G := by
  simp only [ev,term_plus,Finset.sum_add_distrib]
theorem ev_neg (F : Form) : ev J t (fneg F) = - ev J t F := by
  simp only [ev,term_neg,Finset.sum_neg_distrib]
theorem ev_act (g : Bool × Bool) (F : Form) : ev J t (fact g F) = actA g (ev J t F) := by
  simp only [ev,term_act,map_sum]
theorem ev_zero : ev J t ((0,0),0) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [term,row,lift4]
theorem ev_one (j : ℕ) (h : j < J) : ev J t (one j) = t j := by
  rw [ev,Finset.sum_eq_single j]
  · simp only [term,one,row,Nat.testBit_two_pow_self,Nat.zero_testBit]
    change 1 • t j + 0 = _
    simp
  · intro k _ hk
    simp only [term,one,row,Nat.testBit_two_pow_of_ne hk.symm,Nat.zero_testBit]
    change 0 • t k + 0 = _
    simp
  · intro hn; exact absurd (Finset.mem_range.mpr h) hn

/-! ### Zeilen mit Relatorwerten -/

structure TRow where
  flag : Bool × Bool
  sq : Form × ℕ
  images : List (Form × ℕ)

def seval (f : Form × ℕ → Form × ℕ → Form × ℕ) : List (Form × ℕ) → ℕ → Form × ℕ
  | [],_ => (((0,0),0),0)
  | p::ps,n => if n.testBit 0 then f (seval f ps (n >>> 1)) p else seval f ps (n >>> 1)

def factw : List TRow → ℕ → Form → Form
  | [],_,F => F
  | r::rs,n,F => factw rs (n >>> 1) (if n.testBit 0 then fact r.flag F else F)

def smul : List TRow → Form × ℕ → Form × ℕ → Form × ℕ
  | [],p,q => (fplus p.1 q.1,0)
  | r::rs,p,q =>
    let u := if p.2.testBit 0 then seval (smul rs) r.images (q.2 >>> 1) else (((0,0),0),q.2 >>> 1)
    let v := smul rs (((0,0),0),p.2 >>> 1) u
    let w := if p.2.testBit 0 && q.2.testBit 0 then smul rs v r.sq else v
    (fplus (fplus p.1 (factw (r::rs) p.2 q.1)) w.1,Nat.bit (p.2.testBit 0 ^^ q.2.testBit 0) w.2)

variable {G : Type} [Group G] (ι : Multiplicative A →* G)

/-- Wert eines Paares: Kernanteil mal Normalwort. -/
def val (ys : List G) (p : Form × ℕ) : G := ι (.ofAdd (ev J t p.1)) * PC.word ys p.2

/-- Die Relationen mit eingetragenen Relatorwerten. -/
def TRel : List TRow → List G → Prop
  | [],[] => True
  | r::rs,y::ys => TRel rs ys ∧ (∀ a, y * ι (.ofAdd a) = ι (.ofAdd (actA r.flag a)) * y) ∧
      y * y = val J t ι ys r.sq ∧ ys.map (fun z => y * z * y⁻¹) = r.images.map (val J t ι ys)
  | _,_ => False

theorem word_bit (y : G) (ys : List G) (n : ℕ) :
    PC.word (y::ys) n = PC.word ys (n >>> 1) * (if n.testBit 0 then y else 1) := by
  rw [PC.word]; split <;> simp

theorem word_mkbit (y : G) (ys : List G) (c : Bool) (n : ℕ) :
    PC.word (y::ys) (Nat.bit c n) = PC.word ys n * (if c then y else 1) := by
  rw [word_bit]
  have h1 : Nat.bit c n >>> 1 = n := by cases c <;> simp [Nat.bit,Nat.shiftRight_succ]; omega
  have h2 : (Nat.bit c n).testBit 0 = c := by cases c <;> simp [Nat.bit]
  rw [h1,h2]

variable {J t ι}

theorem factw_val : ∀ (rs : List TRow) (ys : List G), TRel J t ι rs ys → ∀ n F,
    PC.word ys n * ι (.ofAdd (ev J t F)) = ι (.ofAdd (ev J t (factw rs n F))) * PC.word ys n
  | [],[],_,n,F => by simp [PC.word,factw]
  | r::rs,y::ys,h,n,F => by
    rw [word_bit,factw,mul_assoc]
    cases n.testBit 0
    · simp only [Bool.false_eq_true,ite_false,one_mul,mul_one]
      exact factw_val rs ys h.1 _ _
    · simp only [ite_true]
      rw [h.2.1,← ev_act,← mul_assoc,factw_val rs ys h.1,mul_assoc]
  | [],_::_,h,_,_ => h.elim
  | _::_,[],h,_,_ => h.elim

theorem seval_val {f : Form × ℕ → Form × ℕ → Form × ℕ} (ys : List G)
    (hf : ∀ p q, val J t ι ys (f p q) = val J t ι ys p * val J t ι ys q) :
    ∀ (ps : List (Form × ℕ)) (n : ℕ),
      val J t ι ys (seval f ps n) = PC.word (ps.map (val J t ι ys)) n
  | [],n => by simp [seval,val,ev_zero,PC.word,PC.word_zero]
  | p::ps,n => by
    rw [seval,List.map_cons,word_bit]
    split
    · rw [hf,seval_val ys hf]
    · rw [seval_val ys hf,mul_one]

theorem smul_val : ∀ (rs : List TRow) (ys : List G), TRel J t ι rs ys → ∀ p q,
    val J t ι ys (smul rs p q) = val J t ι ys p * val J t ι ys q
  | [],[],_,p,q => by simp [smul,val,ev_plus,PC.word]
  | [],_::_,h,_,_ => h.elim
  | _::_,[],h,_,_ => h.elim
  | r::rs,y::ys,h,p,q => by
    have ih := smul_val rs ys h.1
    have hz (n : ℕ) : val J t ι ys (((0,0),0),n) = PC.word ys n := by simp [val,ev_zero]
    have hconj (n : ℕ) : val J t ι ys (seval (smul rs) r.images n) = y * PC.word ys n * y⁻¹ := by
      rw [seval_val ys ih,← h.2.2.2]
      let c : G →* G := { toFun := fun z => y * z * y⁻¹, map_one' := by simp,
                          map_mul' := fun a b => by simp [mul_assoc] }
      exact PC.word_map c ys n
    have hs (F : Form) (v : Form × ℕ) (c : Bool) :
        val J t ι (y::ys) (fplus F v.1,Nat.bit c v.2) =
          ι (.ofAdd (ev J t F)) * val J t ι ys v * (if c then y else 1) := by
      simp only [val,word_mkbit,ev_plus,ofAdd_add,map_mul,mul_assoc]
    have goal : val J t ι (y::ys) p * val J t ι (y::ys) q =
        ι (.ofAdd (ev J t (fplus p.1 (factw (r::rs) p.2 q.1)))) *
          (PC.word (y::ys) p.2 * PC.word (y::ys) q.2) := by
      have hw := factw_val (r::rs) (y::ys) h p.2 q.1
      simp only [val,ev_plus,ofAdd_add,map_mul]
      calc _ = ι (.ofAdd (ev J t p.1)) * (PC.word (y::ys) p.2 * ι (.ofAdd (ev J t q.1))) *
            PC.word (y::ys) q.2 := by simp only [mul_assoc]
        _ = _ := by rw [hw]; simp only [mul_assoc]
    rw [smul]
    simp only
    rw [hs,goal,mul_assoc]
    congr 1
    rw [word_bit y ys p.2,word_bit y ys q.2]
    generalize p.2 >>> 1 = a
    generalize q.2 >>> 1 = b
    cases p.2.testBit 0 <;> cases q.2.testBit 0 <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,Bool.and_true,Bool.and_false,Bool.xor_false,
        Bool.xor_true,Bool.not_false,Bool.not_true,ih,hz,hconj,mul_one]
    · simp only [mul_assoc]
    · simp only [mul_assoc,inv_mul_cancel,mul_one]
    · rw [← h.2.2.1]
      simp only [mul_assoc,inv_mul_cancel_left]

end Gruppen2048.Fifth
