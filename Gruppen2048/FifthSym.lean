module

public import Gruppen2048.FifthSmul

/-! Symbolisches Rechnen in einer Erweiterung, bei der auch die Wirkung unbekannt bleibt. Der Erzeuger x_k (k < 4)
wirkt auf dem Kern als 1 + o_k, die übrigen trivial. Eine Form (a,b) steht für Σ_j a_j t_j + Σ_k b_{k,j} o_k(t_j);
b_{k,·} liegt in den Bits 40k,…,40k+39. Eine Tafel gilt damit für alle Moduln über demselben Kern. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC

/-- Unipotente Wirkungsteile. -/
structure Op (A : Type) [AddCommGroup A] where
  o : ℕ → A →+ A
  sq : ∀ i j a, o i (o j a) = 0
  two : ∀ i a, o i a + o i a = 0
  four : ∀ a : A, 4 • a = 0

/-- Schalter g < 4: Faktor 1 + o_g; sonst trivial. -/
def fact (g : ℕ) (F : Form) : Form := bif Nat.blt g 4 then (F.1,F.2 ^^^ ((F.1.1 % 2^40) <<< (40*g))) else F

variable {A : Type} [AddCommGroup A] (O : Op A)

def term (F : Form) (j : ℕ) (a : A) : A :=
  (row F.1 j).val • a + ∑ k ∈ Finset.range 4, if F.2.testBit (40*k+j) then O.o k a else 0

def ev (J : ℕ) (t : ℕ → A) (F : Form) : A := ∑ j ∈ Finset.range J, term O F j (t j)

omit O in
theorem val_smul_add (h4 : ∀ a : A, 4 • a = 0) (x y : ZMod 4) (a : A) : (x+y).val • a = x.val • a + y.val • a := by
  rw [ZMod.val_add,← add_smul]
  conv_rhs => rw [← Nat.div_add_mod (x.val+y.val) 4,add_smul,mul_comm,mul_smul,h4,smul_zero,zero_add]

theorem term_plus (F G : Form) (j : ℕ) (a : A) : term O (fplus F G) j a = term O F j a + term O G j a := by
  simp only [term,fplus,row_plus,Pi.add_apply,val_smul_add O.four,Nat.testBit_xor]
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := O.two k a
  cases F.2.testBit (40*k+j) <;> cases G.2.testBit (40*k+j) <;> simp [this]

theorem term_neg (F : Form) (j : ℕ) (a : A) : term O (fneg F) j a = - term O F j a := by
  rw [eq_neg_iff_add_eq_zero,← term_plus]
  have h1 : row (fplus (fneg F) F).1 j = 0 := by
    simp only [fplus,fneg,plus,row,Nat.testBit_xor,Nat.testBit_and]
    cases F.1.1.testBit j <;> cases F.1.2.testBit j <;> decide
  have h2 : (fplus (fneg F) F).2 = 0 := Nat.xor_self _
  rw [term,h1,h2]
  simp

/-- Wirkung zum Schalter. -/
def actA (g : ℕ) : A →+ A := if g < 4 then AddMonoidHom.id A + O.o g else AddMonoidHom.id A

theorem op_nsmul (k : ℕ) (x : ZMod 4) (a : A) : x.val • O.o k a = if x.val % 2 = 1 then O.o k a else 0 := by
  have h2 := O.two k a
  have : ∀ x : ZMod 4, x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by decide
  rcases this x with h | h | h | h <;> rw [h]
  · simp
  · simp
  · simp [two_nsmul,h2]
  · simp [succ_nsmul,h2]

theorem term_act (g : ℕ) (F : Form) (j : ℕ) (hj : j < 40) (a : A) : term O (fact g F) j a = actA O g (term O F j a) := by
  by_cases hg : g < 4
  · have hb : Nat.blt g 4 = true := Nat.blt_eq.mpr hg
    have e0 : O.o g (∑ k ∈ Finset.range 4, if F.2.testBit (40*k+j) then O.o k a else 0) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun k _ => by split <;> simp [O.sq]
    simp only [actA,ite_eq_left hg,AddMonoidHom.add_apply,AddMonoidHom.id_apply]
    unfold term
    rw [map_add,e0,add_zero,map_nsmul,op_nsmul]
    simp only [fact,hb,Bool.cond_true]
    have hs (k : ℕ) : ((F.1.1 % 2^40) <<< (40*g)).testBit (40*k+j) = (decide (k = g) && F.1.1.testBit j) := by
      rw [Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
      by_cases h : k = g
      · subst h
        have h1 : 40*k+j ≥ 40*k := by omega
        have h2 : 40*k+j-40*k = j := by omega
        simp [h2,hj]
      · by_cases h1 : 40*k+j ≥ 40*g
        · have h2 : ¬ 40*k+j-40*g < 40 := by omega
          simp [h,h2]
        · simp [h,h1]
    have hv : ((row F.1 j).val % 2 = 1) ↔ F.1.1.testBit j = true := by
      simp only [row]; cases F.1.1.testBit j <;> cases F.1.2.testBit j <;> decide
    rw [add_assoc]
    congr 1
    have hsum : (if (row F.1 j).val % 2 = 1 then O.o g a else 0) =
        ∑ k ∈ Finset.range 4, if k = g then (if F.1.1.testBit j = true then O.o g a else 0) else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range 4) g]; simp [hg,hv]
    rw [hsum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.testBit_xor,hs]
    by_cases h : k = g
    · subst h
      have := O.two k a
      cases F.2.testBit (40*k+j) <;> cases F.1.1.testBit j <;> simp [this]
    · simp [h]
  · have hb : Nat.blt g 4 = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact hg
    simp [actA,hg,fact,hb]

variable (J : ℕ) (t : ℕ → A)

theorem ev_plus (F G : Form) : ev O J t (fplus F G) = ev O J t F + ev O J t G := by
  simp only [ev,term_plus,Finset.sum_add_distrib]
theorem ev_neg (F : Form) : ev O J t (fneg F) = - ev O J t F := by
  simp only [ev,term_neg,Finset.sum_neg_distrib]
theorem ev_act (hJ : J ≤ 40) (g : ℕ) (F : Form) : ev O J t (fact g F) = actA O g (ev O J t F) := by
  rw [ev,ev,map_sum]
  exact Finset.sum_congr rfl fun j hj => term_act O g F j ((Finset.mem_range.mp hj).trans_le hJ) _
theorem ev_zero : ev O J t ((0,0),0) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [term,row,lift4]
theorem ev_one (j : ℕ) (h : j < J) : ev O J t (one j) = t j := by
  rw [ev,Finset.sum_eq_single j]
  · simp only [term,one,row,Nat.testBit_two_pow_self,Nat.zero_testBit]
    change 1 • t j + _ = _
    simp
  · intro k _ hk
    simp only [term,one,row,Nat.testBit_two_pow_of_ne hk.symm,Nat.zero_testBit]
    change 0 • t k + _ = _
    simp
  · intro hn; exact absurd (Finset.mem_range.mpr h) hn

/-! ### Zeilen mit Relatorwerten -/

structure TRow where
  flag : ℕ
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
def val (ys : List G) (p : Form × ℕ) : G := ι (.ofAdd (ev O J t p.1)) * PC.word ys p.2

/-- Die Relationen mit eingetragenen Relatorwerten. -/
def TRel : List TRow → List G → Prop
  | [],[] => True
  | r::rs,y::ys => TRel rs ys ∧ (∀ a, y * ι (.ofAdd a) = ι (.ofAdd (actA O r.flag a)) * y) ∧
      y * y = val O J t ι ys r.sq ∧ ys.map (fun z => y * z * y⁻¹) = r.images.map (val O J t ι ys)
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

variable {O J t ι}

theorem factw_val (hJ : J ≤ 40) : ∀ (rs : List TRow) (ys : List G), TRel O J t ι rs ys → ∀ n F,
    PC.word ys n * ι (.ofAdd (ev O J t F)) = ι (.ofAdd (ev O J t (factw rs n F))) * PC.word ys n
  | [],[],_,n,F => by simp [PC.word,factw]
  | r::rs,y::ys,h,n,F => by
    rw [word_bit,factw,mul_assoc]
    cases n.testBit 0
    · simp only [Bool.false_eq_true,ite_false,one_mul,mul_one]
      exact factw_val hJ rs ys h.1 _ _
    · simp only [ite_true]
      rw [h.2.1,← ev_act O J t hJ,← mul_assoc,factw_val hJ rs ys h.1,mul_assoc]
  | [],_::_,h,_,_ => h.elim
  | _::_,[],h,_,_ => h.elim

theorem seval_val {f : Form × ℕ → Form × ℕ → Form × ℕ} (ys : List G)
    (hf : ∀ p q, val O J t ι ys (f p q) = val O J t ι ys p * val O J t ι ys q) :
    ∀ (ps : List (Form × ℕ)) (n : ℕ),
      val O J t ι ys (seval f ps n) = PC.word (ps.map (val O J t ι ys)) n
  | [],n => by simp [seval,val,ev_zero,PC.word,PC.word_zero]
  | p::ps,n => by
    rw [seval,List.map_cons,word_bit]
    split
    · rw [hf,seval_val ys hf]
    · rw [seval_val ys hf,mul_one]

theorem smul_val (hJ : J ≤ 40) : ∀ (rs : List TRow) (ys : List G), TRel O J t ι rs ys → ∀ p q,
    val O J t ι ys (smul rs p q) = val O J t ι ys p * val O J t ι ys q
  | [],[],_,p,q => by simp [smul,val,ev_plus,PC.word]
  | [],_::_,h,_,_ => h.elim
  | _::_,[],h,_,_ => h.elim
  | r::rs,y::ys,h,p,q => by
    have ih := smul_val hJ rs ys h.1
    have hz (n : ℕ) : val O J t ι ys (((0,0),0),n) = PC.word ys n := by simp [val,ev_zero]
    have hconj (n : ℕ) : val O J t ι ys (seval (smul rs) r.images n) = y * PC.word ys n * y⁻¹ := by
      rw [seval_val ys ih,← h.2.2.2]
      let c : G →* G := { toFun := fun z => y * z * y⁻¹, map_one' := by simp,
                          map_mul' := fun a b => by simp [mul_assoc] }
      exact PC.word_map c ys n
    have hs (F : Form) (v : Form × ℕ) (c : Bool) :
        val O J t ι (y::ys) (fplus F v.1,Nat.bit c v.2) =
          ι (.ofAdd (ev O J t F)) * val O J t ι ys v * (if c then y else 1) := by
      simp only [val,word_mkbit,ev_plus,ofAdd_add,map_mul,mul_assoc]
    have goal : val O J t ι (y::ys) p * val O J t ι (y::ys) q =
        ι (.ofAdd (ev O J t (fplus p.1 (factw (r::rs) p.2 q.1)))) *
          (PC.word (y::ys) p.2 * PC.word (y::ys) q.2) := by
      have hw := factw_val hJ (r::rs) (y::ys) h p.2 q.1
      simp only [val,ev_plus,ofAdd_add,map_mul]
      calc _ = ι (.ofAdd (ev O J t p.1)) * (PC.word (y::ys) p.2 * ι (.ofAdd (ev O J t q.1))) *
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

end Gruppen2048.Fifth.Sym
