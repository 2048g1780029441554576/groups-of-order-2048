module

public import Gruppen2048.FifthSymCond
public import Gruppen2048.FifthSpace

/-! Einsetzen eines Moduls A in die symbolischen Formen. Die Bitspalten der Formen hängen nur vom Kern ab;
für jedes Modul werden sie mit den Matrizen von o_k zu Matrizen über ℤ/4 zusammengesetzt. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent

/-- Drei Erzeuger von A mit Relationen; md p = 2, 1, 0: Ordnung vier, zwei, eins. -/
structure Md (A : Type) [AddCommGroup A] where
  g : ℕ → A
  md : ℕ → ℕ
  lt : ∀ p, md p < 3

variable {A : Type} [AddCommGroup A]

/-- Gewicht: x·g = 0 genau dann, wenn wt·x = 0. -/
def wt (m : ℕ) : ZMod 4 := match m with | 0 => 0 | 1 => 2 | _ => 1

def Md.pr (E : Md A) (x : ℕ → ZMod 4) : A := ∑ p ∈ Finset.range 3, (x p).val • E.g p

/-- Die Erzeuger sind richtig: Kern und Bild von pr. -/
structure Md.Ok (E : Md A) : Prop where
  four : ∀ a : A, 4 • a = 0
  ker : ∀ x, E.pr x = 0 ↔ ∀ p < 3, wt (E.md p) * x p = 0
  onto : ∀ a, ∃ x, E.pr x = a

theorem Md.pr_add {E : Md A} (h : ∀ a : A, 4 • a = 0) (x y : ℕ → ZMod 4) : E.pr (x+y) = E.pr x + E.pr y := by
  simp only [Md.pr,Pi.add_apply,val_smul_add h,Finset.sum_add_distrib]

/-- s hebt die Folge t. -/
def Lift (E : Md A) (J : ℕ) (s : Seq) (t : ℕ → A) : Prop := ∀ j < J, E.pr (fun p => s (J*p+j)) = t j

/-! ### Zusammengesetzte Zeilen -/

def chunk (m : ℕ) (x : Vec) : Vec := (x.1 % 2^m,x.2 % 2^m)
def join (m : ℕ) (a b c : Vec) : Vec :=
  (a.1 ||| ((b.1 ||| (c.1 <<< m)) <<< m),a.2 ||| ((b.2 ||| (c.2 <<< m)) <<< m))
def num (n : ℕ) : ZMod 4 := lift4 (n.testBit 0) (n.testBit 1)
def smv (n u : ℕ) : Vec := (bif n.testBit 0 then u else 0,bif n.testBit 1 then u else 0)

theorem row_smv (n u i : ℕ) : row (smv n u) i = num n * lift4 (u.testBit i) false := by
  simp only [row,smv,num]
  cases n.testBit 0 <;> cases n.testBit 1 <;> simp only [cond_true,cond_false,Nat.zero_testBit] <;>
    cases u.testBit i <;> decide

theorem row_chunk (m : ℕ) (x : Vec) (i : ℕ) : row (chunk m x) i = if i < m then row x i else 0 := by
  simp only [row,chunk,Nat.testBit_mod_two_pow]
  by_cases h : i < m <;> simp [h,lift4]

theorem join_bit (m a b c i : ℕ) (ha : a < 2^m) (hb : b < 2^m) (hc : c < 2^m) :
    (a ||| ((b ||| (c <<< m)) <<< m)).testBit i =
      if i < m then a.testBit i else if i < m+m then b.testBit (i-m) else c.testBit (i-m-m) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h1 : i < m
  · simp [h1,not_le.mpr h1]
  · have h1' := not_lt.mp h1
    have ha' : a.testBit i = false := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos h1'))
    by_cases h2 : i < m+m
    · have h3 : ¬ m ≤ i-m := by omega
      simp [h1,h1',h2,h3,ha']
    · have h3 : m ≤ i-m := by omega
      have hb' : b.testBit (i-m) = false := Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right two_pos h3))
      simp [h1,h1',h2,h3,ha',hb']

theorem row_join (m : ℕ) (a b c : Vec) (i : ℕ) : row (join m (chunk m a) (chunk m b) (chunk m c)) i =
    if i < m then row a i else if i < m+m then row b (i-m) else if i < m+m+m then row c (i-m-m) else 0 := by
  have hp := Nat.two_pow_pos m
  have h (x : ℕ) : x % 2^m < 2^m := Nat.mod_lt _ hp
  simp only [row,join,chunk]
  rw [join_bit m _ _ _ i (h _) (h _) (h _),join_bit m _ _ _ i (h _) (h _) (h _)]
  by_cases h1 : i < m
  · simp [h1,Nat.testBit_mod_two_pow]
  · by_cases h2 : i < m+m
    · have : i-m < m := by omega
      simp [h1,h2,Nat.testBit_mod_two_pow,this]
    · by_cases h3 : i < m+m+m
      · have : i-m-m < m := by omega
        simp [h1,h2,h3,Nat.testBit_mod_two_pow,this]
      · have : ¬ i-m-m < m := by omega
        simp [h1,h2,h3,Nat.testBit_mod_two_pow,this,lift4]

/-- Bitspalten zu einem Relator. -/
abbrev UC := Vec × (ℕ × ℕ × ℕ × ℕ)
def ucol (Ds : List Form) (j : ℕ) : UC :=
  ((bits (Ds.map fun D => D.1.1.testBit j),bits (Ds.map fun D => D.1.2.testBit j)),
    bits (Ds.map fun D => D.2.testBit (40*0+j)),bits (Ds.map fun D => D.2.testBit (40*1+j)),
    bits (Ds.map fun D => D.2.testBit (40*2+j)),bits (Ds.map fun D => D.2.testBit (40*3+j)))
def ucols (J : ℕ) (Ds : List Form) : List UC := (List.range J).map (ucol Ds)

/-- N k p q: Eintrag von o_k von Koordinate p nach q. -/
abbrev Act := ℕ → ℕ → ℕ → ℕ

def cell (N : Act) (p q : ℕ) (U : UC) : Vec :=
  plus (plus (plus (plus (bif Nat.beq p q then U.1 else (0,0)) (smv (N 0 p q) U.2.1)) (smv (N 1 p q) U.2.2.1))
    (smv (N 2 p q) U.2.2.2.1)) (smv (N 3 p q) U.2.2.2.2)
def acol (N : Act) (m p : ℕ) (U : UC) : Vec := join m (chunk m (cell N p 0 U)) (chunk m (cell N p 1 U)) (chunk m (cell N p 2 U))
def acols (N : Act) (m : ℕ) (Us : List UC) : List Vec :=
  Us.map (acol N m 0) ++ (Us.map (acol N m 1) ++ Us.map (acol N m 2))

theorem row_cell (N : Act) (p q : ℕ) (Ds : List Form) (j i : ℕ) (hi : i < Ds.length) :
    row (cell N p q (ucol Ds j)) i = (if p = q then row Ds[i].1 j else 0) +
      ∑ k ∈ Finset.range 4, num (N k p q) * lift4 (Ds[i].2.testBit (40*k+j)) false := by
  have hb (g : Form → Bool) : (bits (Ds.map g)).testBit i = g Ds[i] := by rw [bits_test,getD_map _ _ _ hi]
  simp only [cell,row_plus,Pi.add_apply,row_smv,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,ucol,hb]
  have e : row (bif Nat.beq p q then (bits (Ds.map fun D => D.1.1.testBit j),bits (Ds.map fun D => D.1.2.testBit j)) else (0,0)) i =
      if p = q then row Ds[i].1 j else 0 := by
    by_cases h : p = q
    · have : Nat.beq p q = true := Nat.beq_eq.mpr h
      rw [this,if_pos h]; simp only [cond_true,row,hb]
    · have : Nat.beq p q = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact h
      rw [this,if_neg h]; simp [row,lift4]
  rw [e]
  simp only [add_assoc]

/-- Matrizen von o_k auf den Erzeugern. -/
def Fits (E : Md A) (O : Op A) (N : Act) : Prop := ∀ k < 4, ∀ p < 3, O.o k (E.g p) = E.pr fun q => num (N k p q)

theorem pr_mul {E : Md A} (h : ∀ a : A, 4 • a = 0) (c : ZMod 4) (x : ℕ → ZMod 4) : E.pr (fun p => c * x p) = c.val • E.pr x := by
  simp only [Md.pr,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ZMod.val_mul,← mul_smul]
  conv_rhs => rw [← Nat.div_add_mod (c.val*(x p).val) 4,add_smul,mul_comm,mul_smul,h,smul_zero,zero_add]

theorem pr_zero (E : Md A) : E.pr (fun _ => 0) = 0 := by simp [Md.pr]

theorem pr_sum {E : Md A} (h : ∀ a : A, 4 • a = 0) {ι : Type} (S : Finset ι) (x : ι → ℕ → ZMod 4) :
    E.pr (fun p => ∑ i ∈ S, x i p) = ∑ i ∈ S, E.pr (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using pr_zero E
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]; exact Md.pr_add h _ _

theorem pr_unit {E : Md A} (h : ∀ a : A, 4 • a = 0) (c : ZMod 4) (p : ℕ) (hp : p < 3) :
    E.pr (fun q => if p = q then c else 0) = c.val • E.g p := by
  rw [Md.pr,Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [Ne.symm hq]
  · intro hn; exact absurd (Finset.mem_range.mpr hp) hn

/-- Ein Homomorphismus, auf den Erzeugern durch eine Matrix gegeben. -/
theorem hom_pr {E : Md A} (h : ∀ a : A, 4 • a = 0) (β : A →+ A) (B : ℕ → ℕ → ℕ) (hB : ∀ p < 3, β (E.g p) = E.pr fun q => num (B p q))
    (x : ℕ → ZMod 4) : β (E.pr x) = E.pr fun q => ∑ p ∈ Finset.range 3, x p * num (B p q) := by
  rw [pr_sum h,Md.pr,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [map_nsmul,hB p (Finset.mem_range.mp hp),← pr_mul h]

theorem pr_term {E : Md A} {O : Op A} {N : Act} (hN : Fits E O N) (F : Form) (j : ℕ) (x : ℕ → ZMod 4) :
    term O F j (E.pr x) = E.pr fun q => ∑ p ∈ Finset.range 3, x p * ((if p = q then row F.1 j else 0) +
      ∑ k ∈ Finset.range 4, num (N k p q) * lift4 (F.2.testBit (40*k+j)) false) := by
  have h := O.four
  have h1 : ∀ k ∈ Finset.range 4, (if F.2.testBit (40*k+j) then O.o k (E.pr x) else 0) =
      E.pr fun q => ∑ p ∈ Finset.range 3, x p * (num (N k p q) * lift4 (F.2.testBit (40*k+j)) false) := by
    intro k hk
    cases F.2.testBit (40*k+j)
    · simp only [show lift4 false false = 0 from rfl,mul_zero,Finset.sum_const_zero,pr_zero]; rfl
    · simp only [show lift4 true false = 1 from rfl,mul_one,ite_true]
      exact hom_pr h (O.o k) (N k) (hN k (Finset.mem_range.mp hk)) x
  have h2 : (row F.1 j).val • E.pr x = E.pr fun q => ∑ p ∈ Finset.range 3, x p * (if p = q then row F.1 j else 0) := by
    rw [← pr_mul h]
    simp only [Md.pr]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [mul_ite,mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range 3) q,if_pos hq,mul_comm]
  rw [term,Finset.sum_congr rfl h1,h2,← pr_sum h,← Md.pr_add h]
  congr 1
  funext q
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

theorem lin_three (N : Act) (m J : ℕ) (Us : List UC) (hU : Us.length = J) (x : Seq) (i : ℕ) :
    lin (acols N m Us) x i = ∑ j ∈ Finset.range J, (x j * row (acol N m 0 (Us.getD j default)) i +
      x (J+j) * row (acol N m 1 (Us.getD j default)) i + x (J+J+j) * row (acol N m 2 (Us.getD j default)) i) := by
  have hl : (acols N m Us).length = J + (J + J) := by simp [acols,hU]
  rw [lin,hl,Finset.sum_range_add,Finset.sum_range_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have g (p : ℕ) : (Us.map (acol N m p)).getD j (0,0) = acol N m p (Us.getD j default) := by
    simp [List.getD_eq_getElem?_getD,hU,hj]
  have e0 : (acols N m Us).getD j (0,0) = acol N m 0 (Us.getD j default) := by
    rw [acols,getD_left _ _ _ _ (by simp [hU,hj]),g]
  have e1 : (acols N m Us).getD (J+j) (0,0) = acol N m 1 (Us.getD j default) := by
    rw [acols,getD_right _ _ _ _ (by simp [hU]),getD_left _ _ _ _ (by simp [hU,hj])]
    simp only [List.length_map,hU,Nat.add_sub_cancel_left]; exact g 1
  have e2 : (acols N m Us).getD (J+(J+j)) (0,0) = acol N m 2 (Us.getD j default) := by
    rw [acols,getD_right _ _ _ _ (by simp [hU]),getD_right _ _ _ _ (by simp [hU])]
    simp only [List.length_map,hU,Nat.add_sub_cancel_left]; exact g 2
  rw [e0,e1,e2]
  simp only [add_assoc]

/-- Auswertung einer Formenliste ist Matrix mal Hebung. -/
theorem lift_list {E : Md A} {O : Op A} {N : Act} (hN : Fits E O N) {J : ℕ} {s : Seq} {t : ℕ → A} (hs : Lift E J s t)
    (Ds : List Form) : Lift E Ds.length (lin (acols N Ds.length (ucols J Ds)) s) (listVal O J t Ds) := by
  intro k hk
  have hU (j : ℕ) (hj : j < J) : (ucols J Ds).getD j default = ucol Ds j := by
    simp [ucols,List.getD_eq_getElem?_getD,hj]
  have e : listVal O J t Ds k = ev O J t Ds[k] := by simp [listVal,hk]
  have h1 : ∀ j ∈ Finset.range J, term O Ds[k] j (t j) = E.pr fun q => ∑ p ∈ Finset.range 3,
      s (J*p+j) * row (cell N p q (ucol Ds j)) k := by
    intro j hj
    rw [← hs j (Finset.mem_range.mp hj),pr_term hN]
    simp only [row_cell N _ _ Ds j k hk]
  rw [e,ev,Finset.sum_congr rfl h1,← pr_sum O.four]
  simp only [Md.pr]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq := Finset.mem_range.mp hq
  congr 2
  rw [lin_three N _ J _ (by simp [ucols])]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hU j (Finset.mem_range.mp hj)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,acol,row_join,mul_zero,mul_one,mul_two]
  interval_cases q
  · have : Ds.length*0+k = k := by omega
    simp only [this,hk,ite_true]
  · have h1 : ¬ Ds.length*1+k < Ds.length := by omega
    have h2 : Ds.length*1+k < Ds.length+Ds.length := by omega
    have h3 : Ds.length*1+k-Ds.length = k := by omega
    simp only [h1,h2,h3,ite_true,ite_false]
  · have h1 : ¬ Ds.length*2+k < Ds.length := by omega
    have h2 : ¬ Ds.length*2+k < Ds.length+Ds.length := by omega
    have h3 : Ds.length*2+k < Ds.length+Ds.length+Ds.length := by omega
    have h4 : Ds.length*2+k-Ds.length-Ds.length = k := by omega
    simp only [h1,h2,h3,h4,ite_true,ite_false]

/-! ### Ein Automorphismus von A auf den Ausgaben -/

def scv (n : ℕ) (w : Vec) : Vec := plus (bif n.testBit 0 then w else (0,0)) (bif n.testBit 1 then twice w else (0,0))
def part (m q : ℕ) (w : Vec) : Vec := (w.1 >>> (m*q),w.2 >>> (m*q))
def outCell (B : ℕ → ℕ → ℕ) (m q : ℕ) (w : Vec) : Vec :=
  plus (plus (scv (B 0 q) (part m 0 w)) (scv (B 1 q) (part m 1 w))) (scv (B 2 q) (part m 2 w))
def outV (B : ℕ → ℕ → ℕ) (m : ℕ) (w : Vec) : Vec :=
  join m (chunk m (outCell B m 0 w)) (chunk m (outCell B m 1 w)) (chunk m (outCell B m 2 w))

theorem row_scv (n : ℕ) (w : Vec) (i : ℕ) : row (scv n w) i = row w i * num n := by
  simp only [scv,row_plus,Pi.add_apply,num]
  have h2 : row (twice w) i = row w i + row w i := by rw [row_twice]; rfl
  cases n.testBit 0 <;> cases n.testBit 1 <;> simp only [cond_true,cond_false,h2] <;>
    (generalize row w i = x; revert x; try simp only [row,Nat.zero_testBit]) <;> decide

theorem row_part (m q : ℕ) (w : Vec) (i : ℕ) : row (part m q w) i = row w (m*q+i) := by
  simp [row,part,Nat.testBit_shiftRight]

def FitsOut (E : Md A) (β : A →+ A) (B : ℕ → ℕ → ℕ) : Prop := ∀ p < 3, β (E.g p) = E.pr fun q => num (B p q)

theorem lift_out {E : Md A} (h : ∀ a : A, 4 • a = 0) {β : A →+ A} {B : ℕ → ℕ → ℕ} (hB : FitsOut E β B) {m : ℕ} {v : ℕ → A} {w : Vec}
    (hw : Lift E m (row w) v) : Lift E m (row (outV B m w)) (fun j => β (v j)) := by
  intro k hk
  change _ = β (v k)
  rw [← hw k hk,hom_pr h β B hB]
  simp only [Md.pr]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq := Finset.mem_range.mp hq
  congr 2
  have key (q : ℕ) : ∑ p ∈ Finset.range 3, row w (m*p+k) * num (B p q) = row (outCell B m q w) k := by
    simp only [outCell,row_plus,Pi.add_apply,row_scv,row_part,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw [key,outV,row_join]
  interval_cases q
  · have : m*0+k = k := by omega
    simp only [this,hk,ite_true]
  · have h1 : ¬ m*1+k < m := by omega
    have h2 : m*1+k < m+m := by omega
    have h3 : m*1+k-m = k := by omega
    simp only [h1,h2,h3,ite_true,ite_false]
  · have h1 : ¬ m*2+k < m := by omega
    have h2 : ¬ m*2+k < m+m := by omega
    have h3 : m*2+k < m+m+m := by omega
    have h4 : m*2+k-m-m = k := by omega
    simp only [h1,h2,h3,h4,ite_true,ite_false]

end Gruppen2048.Fifth.Sym
