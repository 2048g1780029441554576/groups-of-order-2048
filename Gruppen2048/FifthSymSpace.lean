module

public import Gruppen2048.FifthSymLin
public import Gruppen2048.FifthState

/-! H²(Q,A) als Rechenmodell. Statt Ordnungen von Erzeugnissen genügt eine Zerlegung der Eins:
jeder gültige Vektor ist Basisanteil L plus Randanteil R plus Vielfaches der Konsistenzgleichungen. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent

variable {A : Type} [AddCommGroup A] {E : Md A}

/-! ### Sichtbare Bits -/

def blk (J : ℕ) (b0 b1 b2 : Bool) : ℕ :=
  (bif b0 then 2^J-1 else 0) ||| (((bif b1 then 2^J-1 else 0) ||| ((bif b2 then 2^J-1 else 0) <<< J)) <<< J)
def seen (md : ℕ → ℕ) (J : ℕ) (u : Vec) : Vec :=
  (u.1 &&& blk J (!Nat.beq (md 0) 0) (!Nat.beq (md 1) 0) (!Nat.beq (md 2) 0),
    u.2 &&& blk J (Nat.beq (md 0) 2) (Nat.beq (md 1) 2) (Nat.beq (md 2) 2))
def same (u w : Vec) : Bool := Nat.beq u.1 w.1 && Nat.beq u.2 w.2
/-- Vielfaches, das für unsichtbare Vielfache steht. -/
def ann (m : ℕ) (u : Vec) : Vec := match m with | 2 => (0,0) | 1 => twice u | _ => u

theorem same_eq {u w : Vec} (h : same u w = true) : u = w := by
  rw [same,Bool.and_eq_true] at h
  exact Prod.ext (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)

/-- Folgen, die Null heben. -/
def Zr (md : ℕ → ℕ) (J : ℕ) (s : Seq) : Prop := ∀ p < 3, ∀ j < J, wt (md p) * s (J*p+j) = 0
def nu (a i : ℕ) : ZMod 4 := if i < a then 1 else 2
theorem blk_bit (J : ℕ) (b0 b1 b2 : Bool) (j : ℕ) (hj : j < J) :
    (blk J b0 b1 b2).testBit (J*0+j) = b0 ∧ (blk J b0 b1 b2).testBit (J*1+j) = b1 ∧ (blk J b0 b1 b2).testBit (J*2+j) = b2 := by
  have h (b : Bool) : (bif b then 2^J-1 else 0) < 2^J := by
    have := Nat.two_pow_pos J
    cases b <;> simp
  have hb (b : Bool) : (bif b then 2^J-1 else 0).testBit j = b := by
    cases b
    · simp
    · simp [Nat.testBit_two_pow_sub_one,hj]
  refine ⟨?_,?_,?_⟩ <;> rw [blk,join_bit J _ _ _ _ (h _) (h _) (h _)]
  · have h1 : J*0+j = j := by omega
    simp only [h1,hj,ite_true,hb]
  · have h1 : ¬ J*1+j < J := by omega
    have h2 : J*1+j < J+J := by omega
    have h3 : J*1+j-J = j := by omega
    simp only [h1,h2,h3,ite_true,ite_false,hb]
  · have h1 : ¬ J*2+j < J := by omega
    have h2 : ¬ J*2+j < J+J := by omega
    have h3 : J*2+j-J-J = j := by omega
    simp only [h1,h2,h3,ite_false,hb]

theorem seen_zr {md : ℕ → ℕ} (hm : ∀ p, md p < 3) {J : ℕ} {u w : Vec} (h : seen md J u = seen md J w) : Zr md J (row u - row w) := by
  intro p hp j hj
  have h1 := congrArg (fun v : Vec => v.1.testBit (J*p+j)) h
  have h2 := congrArg (fun v : Vec => v.2.testBit (J*p+j)) h
  simp only [seen,Nat.testBit_and] at h1 h2
  obtain ⟨a0,a1,a2⟩ := blk_bit J (!Nat.beq (md 0) 0) (!Nat.beq (md 1) 0) (!Nat.beq (md 2) 0) j hj
  obtain ⟨b0,b1,b2⟩ := blk_bit J (Nat.beq (md 0) 2) (Nat.beq (md 1) 2) (Nat.beq (md 2) 2) j hj
  have e1 : (blk J (!Nat.beq (md 0) 0) (!Nat.beq (md 1) 0) (!Nat.beq (md 2) 0)).testBit (J*p+j) = !Nat.beq (md p) 0 := by
    interval_cases p <;> assumption
  have e2 : (blk J (Nat.beq (md 0) 2) (Nat.beq (md 1) 2) (Nat.beq (md 2) 2)).testBit (J*p+j) = Nat.beq (md p) 2 := by
    interval_cases p <;> assumption
  rw [e1] at h1; rw [e2] at h2
  rw [Pi.sub_apply,row,row]
  have hc : md p = 0 ∨ md p = 1 ∨ md p = 2 := by have := hm p; omega
  revert h1 h2
  rcases hc with h | h | h <;> rw [h] <;> cases u.1.testBit (J*p+j) <;> cases u.2.testBit (J*p+j) <;>
    cases w.1.testBit (J*p+j) <;> cases w.2.testBit (J*p+j) <;> decide

theorem Zr.add {md : ℕ → ℕ} {J : ℕ} {s t : Seq} (hs : Zr md J s) (ht : Zr md J t) : Zr md J (s+t) :=
  fun p hp j hj => by rw [Pi.add_apply,mul_add,hs p hp j hj,ht p hp j hj,add_zero]
theorem Zr.sum {md : ℕ → ℕ} {J : ℕ} {ι : Type} (S : Finset ι) (g : ι → Seq) (h : ∀ i ∈ S, Zr md J (g i)) : Zr md J (∑ i ∈ S, g i) :=
  fun p hp j hj => by rw [Finset.sum_apply,Finset.mul_sum]; exact Finset.sum_eq_zero fun i hi => h i hi p hp j hj
theorem split_index {J i : ℕ} (h : i < 3*J) : ∃ q < 3, ∃ j < J, i = J*q+j := by
  have hJ : 0 < J := by omega
  exact ⟨i/J,Nat.div_lt_of_lt_mul (by omega),i%J,Nat.mod_lt _ hJ,(Nat.div_add_mod i J).symm⟩

theorem Zr.at {md : ℕ → ℕ} {J : ℕ} {s : Seq} (h : Zr md J s) {i : ℕ} (hi : i < 3*J) : wt (md (i/J)) * s i = 0 := by
  obtain ⟨q,hq,k,hk,rfl⟩ := split_index hi
  have : (J*q+k)/J = q := by rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hk,add_zero]
  rw [this]; exact h q hq k hk

/-- Unsichtbare Vorfaktoren: x·u ist Vielfaches von ann u. -/
theorem ann_row {m : ℕ} (hm : m < 3) {x : ZMod 4} (h : wt m * x = 0) (u : Vec) : ∃ y : ZMod 4, ∀ i, x * row u i = y * row (ann m u) i := by
  have hc : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact ⟨x,fun i => rfl⟩
  · have hx : x = 0 ∨ x = 2 := by revert h; revert x; decide
    rcases hx with rfl | rfl
    · exact ⟨0,fun i => by simp⟩
    · refine ⟨1,fun i => ?_⟩
      simp only [ann,row_twice,Pi.add_apply]; rw [one_mul]; exact two_mul _
  · have hx : x = 0 := by revert h; revert x; decide
    exact ⟨0,fun i => by rw [hx,zero_mul,zero_mul]⟩

/-! ### Hebungen -/

section
variable (hE : E.Ok)
include hE

theorem lift_iff {J : ℕ} (s : Seq) : Lift E J s 0 ↔ Zr E.md J s := by
  constructor
  · intro h p hp j hj; exact (hE.ker _).mp (h j hj) p hp
  · intro h j hj; exact (hE.ker _).mpr fun p hp => h p hp j hj

theorem Lift.add {J : ℕ} {s s' : Seq} {t t' : ℕ → A} (h : Lift E J s t) (h' : Lift E J s' t') : Lift E J (s+s') (t+t') := by
  intro j hj
  have := Md.pr_add (E := E) hE.four (fun p => s (J*p+j)) (fun p => s' (J*p+j))
  rw [h j hj,h' j hj] at this; exact this

theorem Lift.mul {J : ℕ} {s : Seq} {t : ℕ → A} (h : Lift E J s t) (c : ZMod 4) : Lift E J (fun i => c * s i) (fun j => c.val • t j) := by
  intro j hj
  have := pr_mul (E := E) hE.four c (fun p => s (J*p+j))
  rw [h j hj] at this; exact this

theorem Lift.neg {J : ℕ} {s : Seq} {t : ℕ → A} (h : Lift E J s t) : Lift E J (-s) (-t) := by
  have h1 := Lift.mul hE h 3
  intro j hj
  have e : (fun p => (-s) (J*p+j)) = fun p => 3 * s (J*p+j) := by
    funext p
    have : ∀ x : ZMod 4, -x = 3*x := by decide
    exact this _
  rw [e]
  refine (h1 j hj).trans ?_
  change 3 • t j = -t j
  rw [eq_neg_iff_add_eq_zero,← succ_nsmul]; exact hE.four _

theorem Lift.eq {J : ℕ} {s s' : Seq} {t t' : ℕ → A} (h : Lift E J s t) (h' : Lift E J s' t') (hz : Zr E.md J (s-s')) {j : ℕ} (hj : j < J) :
    t j = t' j := by
  have h1 := (Lift.add hE h (Lift.neg hE h')) j hj
  rw [← sub_eq_add_neg s s',(lift_iff hE _).mpr hz j hj] at h1
  exact (sub_eq_zero.mp ((sub_eq_add_neg _ _).trans h1.symm)).symm ▸ rfl

theorem Lift.zr {J : ℕ} {s s' : Seq} {t : ℕ → A} (h : Lift E J s t) (h' : Lift E J s' t) : Zr E.md J (s-s') := by
  refine (lift_iff hE _).mp ?_
  have := Lift.add hE h (Lift.neg hE h')
  rwa [← sub_eq_add_neg,add_neg_cancel] at this

theorem exists_lift (J : ℕ) (t : ℕ → A) : ∃ s, Lift E J s t := by
  choose x hx using fun j => hE.onto (t j)
  refine ⟨fun i => x (i%J) (i/J),fun j hj => ?_⟩
  rw [← hx j]
  congr 1
  funext p
  have h1 : (J*p+j)%J = j := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have h2 : (J*p+j)/J = p := by rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,add_zero]
  change x ((J*p+j)%J) ((J*p+j)/J) = x j p
  rw [h1,h2]

theorem lift_self (J : ℕ) (s : Seq) : Lift E J s (fun j => E.pr fun p => s (J*p+j)) := fun _ _ => rfl

end

/-! ### Matrizen -/

theorem lin_smul (T : List Vec) (y : ZMod 4) (s : Seq) (i : ℕ) : lin T (fun k => y * s k) i = y * lin T s i := by
  simp only [lin,Finset.mul_sum,mul_assoc]

/-- Verkettung zweier Matrizen, Zeile für Zeile. -/
theorem lin_lin (T L : List Vec) (s : Seq) (i : ℕ) :
    lin T (lin L s) i = ∑ j ∈ Finset.range L.length, s j * row (comb T (L.getD j (0,0)).1 (L.getD j (0,0)).2) i := by
  have e : lin L s = ∑ j ∈ Finset.range L.length, fun k => s j * row (L.getD j (0,0)) k := by
    funext k; rw [Finset.sum_apply]; rfl
  rw [e]
  change linHom T _ i = _
  rw [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change lin T _ i = _
  rw [lin_smul,row_comb]

theorem seen_zero (md : ℕ → ℕ) (J : ℕ) : seen md J (0,0) = (0,0) := by simp [seen]

/-- Matrizen, die unsichtbare Vielfache auf Null abbilden. -/
def killsL (md : ℕ → ℕ) (m : ℕ) (C : List Vec) : Bool :=
  Nat.beq C.length (3*m) && (List.range (3*m)).all fun k => same (ann (md (k/m)) (C.getD k (0,0))) (0,0)

theorem killsL_lin {md : ℕ → ℕ} (hm : ∀ p, md p < 3) {m : ℕ} {C : List Vec} (h : killsL md m C = true) {s : Seq}
    (hs : Zr md m s) : lin C s = 0 := by
  simp only [killsL,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,List.mem_range] at h
  funext i
  rw [lin,h.1]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  obtain ⟨y,hy⟩ := ann_row (hm (k/m)) (hs.at hk) (C.getD k (0,0))
  rw [hy,same_eq (h.2 k hk),row_zero,Pi.zero_apply,mul_zero]

/-- Zeile i wird mit nu a i gewichtet. -/
def sc (n a : ℕ) (u : Vec) : Vec := (u.1 % 2^a,(u.2 % 2^a) ||| (((u.1 % 2^n) >>> a) <<< a))
def trimV (n a : ℕ) (u : Vec) : Vec := (u.1 % 2^n,u.2 % 2^a)

theorem row_sc (n a i : ℕ) (hi : i < n) (u : Vec) : row (sc n a u) i = nu a i * row u i := by
  simp only [row,sc,nu,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : i < a
  · simp [h,not_le.mpr h]
  · have h1 := not_lt.mp h
    have h2 : a + (i-a) = i := by omega
    simp only [h,h1,h2,hi,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_or,ite_false]
    cases u.1.testBit i <;> cases u.2.testBit i <;> decide

/-! ### Dünn besetzte Matrizen -/

def combS : List (ℕ × Vec) → Vec → Vec
  | [],_ => (0,0)
  | (k,v)::P,u => plus (plus (bif u.1.testBit k then v else (0,0)) (bif u.2.testBit k then twice v else (0,0))) (combS P u)

def linS : List (ℕ × Vec) → Seq → Seq
  | [],_ => 0
  | (k,v)::P,s => (fun i => s k * row v i) + linS P s

theorem row_combS : ∀ (P : List (ℕ × Vec)) (u : Vec), row (combS P u) = linS P (row u)
  | [],u => by rw [combS,linS]; exact row_zero
  | (k,v)::P,u => by
    rw [combS,linS,row_plus,row_combS P u,row_plus]
    congr 1
    funext i
    have h2 : row (twice v) i = row v i + row v i := by rw [row_twice]; rfl
    simp only [Pi.add_apply]
    change _ = lift4 _ _ * _
    cases u.1.testBit k <;> cases u.2.testBit k <;> simp only [cond_true,cond_false,h2,row_zero,Pi.zero_apply] <;>
      generalize row v i = x <;> revert x <;> decide

theorem linS_lin (T : List Vec) (s : Seq) (i : ℕ) : ∀ P : List (ℕ × Vec),
    linS P (lin T s) i = ∑ j ∈ Finset.range T.length, s j * row (combS P (T.getD j (0,0))) i
  | [] => by simp only [combS,linS,row_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  | (k,v)::P => by
    have h := linS_lin T s i P
    have e (j : ℕ) : s j * row (combS ((k,v)::P) (T.getD j (0,0))) i =
        s j * row (T.getD j (0,0)) k * row v i + s j * row (combS P (T.getD j (0,0))) i := by
      rw [row_combS,row_combS,linS,Pi.add_apply]; ring
    rw [linS,Pi.add_apply,h,Finset.sum_congr rfl fun j _ => e j,Finset.sum_add_distrib,← Finset.sum_mul]; rfl

def killsS (md : ℕ → ℕ) (J m : ℕ) (P : List (ℕ × Vec)) : Bool :=
  P.all fun p => Nat.blt p.1 (3*m) && same (seen md J (ann (md (p.1/m)) p.2)) (0,0)

theorem killsS_lin {md : ℕ → ℕ} (hm : ∀ p, md p < 3) {J m : ℕ} {s : Seq} (hs : Zr md m s) : ∀ P : List (ℕ × Vec),
    killsS md J m P = true → Zr md J (linS P s)
  | [],_ => fun p _ j _ => by rw [linS]; exact mul_zero _
  | (k,v)::P,h => by
    simp only [killsS,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at h
    refine Zr.add ?_ (killsS_lin hm hs P h.2)
    obtain ⟨y,hy⟩ := ann_row (hm (k/m)) (hs.at h.1.1) v
    have h1 := seen_zr hm ((same_eq h.1.2).trans (seen_zero md J).symm)
    intro p hp j hj
    have h2 := h1 p hp j hj
    rw [Pi.sub_apply,row_zero,Pi.zero_apply,sub_zero] at h2
    change wt (md p) * (s k * row _ _) = 0
    rw [hy,mul_left_comm,h2,mul_zero]

def killsK (md : ℕ → ℕ) (m : ℕ) (P : List (ℕ × Vec)) : Bool :=
  P.all fun p => Nat.blt p.1 (3*m) && same (ann (md (p.1/m)) p.2) (0,0)

theorem killsK_lin {md : ℕ → ℕ} (hm : ∀ p, md p < 3) {m : ℕ} {s : Seq} (hs : Zr md m s) : ∀ P : List (ℕ × Vec),
    killsK md m P = true → linS P s = 0
  | [],_ => rfl
  | (k,v)::P,h => by
    simp only [killsK,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at h
    rw [linS,killsK_lin hm hs P h.2,add_zero]
    obtain ⟨y,hy⟩ := ann_row (hm (k/m)) (hs.at h.1.1) v
    funext i
    rw [hy,same_eq h.1.2,row_zero,Pi.zero_apply,mul_zero]

/-! ### Das Modell -/

variable {Q : Type} [Group Q] {O : Op A} {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs : List ℕ} {J : ℕ}

theorem tl_out (F : Frame O φ rs xs gs J) (f : cocycles φ) {j : ℕ} (hj : J ≤ j) : tl rs xs f j = 0 := by
  have hc : (relators rs (xs.map (sec f))).length = J := by
    rw [← F.count]; exact relators_length _ _ _ (by simp)
  rw [tl,tlc,sec_list,List.getElem?_eq_none (hc ▸ hj)]; rfl

theorem tl_ker (F : Frame O φ rs xs gs J) {f : cocycles φ} (h : ∀ j < J, tl rs xs f j = 0) : f ∈ edges φ :=
  edge_of_tl F.bounded F.pres f fun j => if hj : j < J then h j hj else tl_out F f (not_lt.mp hj)

def tlHom (rs : Code) (xs : List Q) (φ : Q →* AddAut A) : cocycles φ →+ (ℕ → A) := AddMonoidHom.mk' (tl rs xs) (tl_add rs xs)

/-- Gleichungsformen des Kerns. -/
def condForms (rs : Code) (gs : List ℕ) : List Form := (allConds (withTails one rs gs 0)).map diff
def edgeForms (rs : Code) (gs : List ℕ) : List Form :=
  forms (withTails (fun _ => ((0,0),0)) rs gs 0) rs ((List.range rs.length).map fun i => (one i,2^i))
def moveForms (rs : Code) (gs ns : List ℕ) : List Form :=
  forms (withTails one rs gs 0) rs (ns.map fun m => (((0,0),0),m))

/-- Einmal je Kern geprüfte symbolische Daten. -/
structure Base1 (rs : Code) (gs : List ℕ) (J m : ℕ) (UP UB : List UC) : Prop where
  flag : flagOk (withTails one rs gs 0) = true
  same : (allConds (withTails one rs gs 0)).all Same = true
  esame : (sides (smul (withTails (fun _ => ((0,0),0)) rs gs 0)) rs ((List.range rs.length).map fun i => (one i,2^i))).all Same = true
  len : (condForms rs gs).length = m
  elen : (edgeForms rs gs).length = J
  up : ucols J (condForms rs gs) = UP
  ub : ucols rs.length (edgeForms rs gs) = UB

/-- Rechendaten je Modul. -/
structure Dat where
  zs : List Vec
  a : ℕ
  L : List Vec
  P : List Vec
  R : List Vec
  E : List Vec
  H : List Vec
  W : List Vec
  V : List Vec
  K : List (ℕ × Vec)
  C : List (ℕ × Vec)
  qs : List Vec
  bs : List Vec
  ps : List Vec

def sameL : List Vec → List Vec → Bool
  | [],[] => true
  | u::us,w::ws => same u w && sameL us ws
  | _,_ => false

theorem sameL_eq : ∀ {u w : List Vec}, sameL u w = true → u = w
  | [],[],_ => rfl
  | [],_::_,h => absurd h Bool.false_ne_true
  | _::_,[],h => absurd h Bool.false_ne_true
  | u::us,w::ws,h => by
    rw [sameL,Bool.and_eq_true] at h
    rw [same_eq h.1,sameL_eq h.2]

/-- L: Koordinaten der Klasse (gewichtet). Zerlegung: s = zs·P + bs·R + C·ps + H·E, wobei 2E = K·ps und 2H = zs·W + bs·V. -/
def datOk (md : ℕ → ℕ) (N : Act) (J r m : ℕ) (UP UB : List UC) (D : Dat) : Bool :=
  let n := D.zs.length
  (sameL (acols N J UB) D.bs && sameL (acols N m UP) D.ps) && (Nat.ble D.a n && (killsL md J D.L &&
  ((Nat.beq D.P.length (3*J) && (Nat.beq D.R.length (3*J) && (Nat.beq D.E.length (3*J) && (Nat.beq D.W.length D.H.length && Nat.beq D.V.length D.H.length)))) &&
  (killsS md J m D.C && (killsK md m D.K &&
  ((List.range (3*J)).all (fun j =>
    let c := D.ps.getD j (0,0); let l := D.P.getD j (0,0); let v := D.R.getD j (0,0); let e := D.E.getD j (0,0)
    same (seen md J (plus (plus (plus (comb D.zs l.1 l.2) (comb D.bs v.1 v.2)) (combS D.C c)) (comb D.H e.1 e.2))) (seen md J (2^j,0)) &&
      same (twice e) (combS D.K c)) &&
  ((List.range D.H.length).all (fun i =>
    let w := D.W.getD i (0,0); let v := D.V.getD i (0,0)
    same (seen md J (plus (comb D.zs w.1 w.2) (comb D.bs v.1 v.2))) (seen md J (twice (D.H.getD i (0,0))))) &&
  ((List.range n).all (fun i =>
    let z := D.zs.getD i (0,0); let q := D.qs.getD i (0,0)
    same (comb D.L z.1 z.2) (bif Nat.blt i D.a then (2^i,0) else (0,2^i)) && (same (seen md m (comb D.ps z.1 z.2)) (0,0) &&
      (Nat.blt i D.a || same (seen md J (comb D.bs q.1 q.2)) (seen md J (twice z))))) &&
  (List.range (3*r)).all (fun k => let b := D.bs.getD k (0,0); same (comb D.L b.1 b.2) (0,0))))))))))

/-- Voraussetzungen des Modells. -/
structure Sp (E : Md A) (O : Op A) (N : Act) (φ : Q →* AddAut A) (rs : Code) (xs : List Q) (gs : List ℕ) (J m : ℕ)
    (UP UB : List UC) (D : Dat) : Prop where
  gen : E.Ok
  frame : Frame O φ rs xs gs J
  small : rs.length ≤ 40
  fits : Fits E O N
  base : Base1 rs gs J m UP UB
  ok : datOk E.md N J rs.length m UP UB D = true

section Model

variable {N : Act} {m : ℕ} {UP UB : List UC} {D : Dat} (S : Sp E O N φ rs xs gs J m UP UB D)
include S

theorem Sp.kills (f : cocycles φ) {s : Seq} (hs : Lift E J s (tl rs xs f)) : Zr E.md m (lin (acols N m UP) s) := by
  have h := lift_list S.fits hs (condForms rs gs)
  rw [S.base.len,S.base.up] at h
  refine (lift_iff S.gen _).mp fun i hi => (h i hi).trans ?_
  rw [listVal,condForms,List.getElem?_map]
  cases h : (allConds (withTails one rs gs 0))[i]? with
  | none => rfl
  | some p =>
    have hp := List.mem_of_getElem? h
    exact S.frame.conds f hp (List.all_eq_true.mp S.base.same p hp)

/-- Folgen, die die Gleichungen erfüllen, werden realisiert. -/
theorem Sp.real (s : Seq) (h : Zr E.md m (lin (acols N m UP) s)) :
    ∃ f : cocycles φ, Normal rs.length xs f ∧ Lift E J s (tl rs xs f) := by
  have hl := lift_self S.gen J s
  have h1 := lift_list S.fits hl (condForms rs gs)
  rw [S.base.len,S.base.up] at h1
  obtain ⟨f,hf,ht⟩ := S.frame.realize (t := fun j => E.pr fun p => s (J*p+j)) S.base.flag fun p hp => by
    refine ⟨List.all_eq_true.mp S.base.same p hp,?_⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    have hm : i < m := by rw [← S.base.len,condForms,List.length_map]; exact hi
    have h2 := (h1 i hm).symm.trans ((lift_iff S.gen _).mpr h i hm)
    simpa [listVal,condForms,hi] using h2
  exact ⟨f,hf,fun j hj => (hl j hj).trans (ht j hj).symm⟩

theorem Sp.edge_lift (c : Q → A) (hc : c 1 = 0) (d : ℕ → A) (hcd : ∀ i (h : i < xs.length), c xs[i] = d i) {s : Seq}
    (hs : Lift E rs.length s d) : Lift E J (lin (acols N J UB) s) (tl rs xs (⟨edge φ c,edge_mem φ hc⟩ : cocycles φ)) := by
  have hl := Relations.length S.frame.pres.rels
  have h := lift_list S.fits hs (edgeForms rs gs)
  rw [S.base.elen,S.base.ub] at h
  intro j hj
  rw [h j hj,S.frame.edge S.small c hc (List.all_eq_true.mp S.base.esame) j]
  have : ∀ F : Form, ev O rs.length d F = ev O rs.length (fun i => (xs[i]?.map c).getD 0) F := by
    intro F
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i < xs.length := hl ▸ Finset.mem_range.mp hi
    simp [hi,hcd i hi]
  simp only [listVal,edgeForms]
  congr 2
  funext F; exact this F

/-- Ränder. -/
theorem Sp.rand (s : Seq) : ∃ e ∈ edges φ, Lift E J (lin (acols N J UB) s) (tl rs xs e) := by
  have hl := Relations.length S.frame.pres.rels
  obtain ⟨d,hd⟩ : ∃ d, Lift E rs.length s d := ⟨_,lift_self S.gen _ s⟩
  obtain ⟨c,hc,hcd⟩ : ∃ c : Q → A, c 1 = 0 ∧ ∀ i (h : i < xs.length), c xs[i] = d i := by
    classical
    have hp := S.frame.pres
    have inj : ∀ i (h : i < xs.length) j (h' : j < xs.length), xs[i] = xs[j] → i = j := by
      intro i h j h' he
      rw [← PC.word_single xs i h,← PC.word_single xs j h'] at he
      exact Nat.pow_right_injective (le_refl 2) (hp.unique (Nat.pow_lt_pow_right one_lt_two (hl ▸ h))
        (Nat.pow_lt_pow_right one_lt_two (hl ▸ h')) he)
    have ne : ∀ i (h : i < xs.length), xs[i] ≠ 1 := by
      intro i h he
      rw [← PC.word_single xs i h,← PC.word_zero xs] at he
      exact (Nat.two_pow_pos i).ne' (hp.unique (Nat.pow_lt_pow_right one_lt_two (hl ▸ h)) (Nat.two_pow_pos _) he)
    refine ⟨fun x => if h : ∃ i, ∃ h : i < xs.length, xs[i] = x then d h.choose else 0,?_,?_⟩
    · dsimp only
      rw [dite_eq_right]; rintro ⟨i,h,he⟩; exact ne i h he
    · intro i h
      have hex : ∃ k, ∃ h : k < xs.length, xs[k] = xs[i] := ⟨i,h,rfl⟩
      dsimp only
      rw [dite_eq_left hex]
      obtain ⟨h1,h2⟩ := hex.choose_spec
      rw [inj _ h1 i h h2]
  exact ⟨⟨edge φ c,edge_mem φ hc⟩,⟨c,hc,rfl⟩,S.edge_lift c hc d hcd hd⟩

theorem Sp.rand_conv {e : cocycles φ} (he : e ∈ edges φ) : ∃ s, Lift E J (lin (acols N J UB) s) (tl rs xs e) := by
  obtain ⟨c,hc,h⟩ := he
  obtain rfl : e = ⟨edge φ c,edge_mem φ hc⟩ := Subtype.ext h
  obtain ⟨s,hs⟩ := exists_lift S.gen rs.length fun i => (xs[i]?.map c).getD 0
  exact ⟨s,S.edge_lift c hc _ (fun i h => by simp [h]) hs⟩

/-- Ausgepackte Prüfungen. -/
structure Facts (md : ℕ → ℕ) (J r m : ℕ) (bs ps : List Vec) (D : Dat) : Prop where
  le : D.a ≤ D.zs.length
  L : killsL md J D.L = true
  P : D.P.length = 3*J
  R : D.R.length = 3*J
  E : D.E.length = 3*J
  W : D.W.length = D.H.length
  V : D.V.length = D.H.length
  C : killsS md J m D.C = true
  K : killsK md m D.K = true
  one : ∀ j < 3*J, seen md J (plus (plus (plus (comb D.zs (D.P.getD j (0,0)).1 (D.P.getD j (0,0)).2)
      (comb bs (D.R.getD j (0,0)).1 (D.R.getD j (0,0)).2)) (combS D.C (ps.getD j (0,0))))
      (comb D.H (D.E.getD j (0,0)).1 (D.E.getD j (0,0)).2)) = seen md J (2^j,0)
  even : ∀ j < 3*J, twice (D.E.getD j (0,0)) = combS D.K (ps.getD j (0,0))
  dbl : ∀ i < D.H.length, seen md J (plus (comb D.zs (D.W.getD i (0,0)).1 (D.W.getD i (0,0)).2)
      (comb bs (D.V.getD i (0,0)).1 (D.V.getD i (0,0)).2)) = seen md J (twice (D.H.getD i (0,0)))
  diag : ∀ i < D.zs.length, comb D.L (D.zs.getD i (0,0)).1 (D.zs.getD i (0,0)).2 = if i < D.a then (2^i,0) else (0,2^i)
  ker : ∀ i < D.zs.length, seen md m (comb ps (D.zs.getD i (0,0)).1 (D.zs.getD i (0,0)).2) = (0,0)
  two : ∀ i < D.zs.length, D.a ≤ i → seen md J (comb bs (D.qs.getD i (0,0)).1 (D.qs.getD i (0,0)).2) = seen md J (twice (D.zs.getD i (0,0)))
  bnd : ∀ k < 3*r, comb D.L (bs.getD k (0,0)).1 (bs.getD k (0,0)).2 = (0,0)

theorem Sp.spec : Facts E.md J rs.length m (acols N J UB) (acols N m UP) D := by
  have h := S.ok
  simp only [datOk,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at h
  obtain ⟨⟨h8,h9⟩,h1,h2,⟨a1,a2,a3,a4,a5⟩,h3,h4,h5,h6,h7,h10⟩ := h
  rw [sameL_eq h8,sameL_eq h9]
  refine ⟨h1,h2,a1,a2,a3,a4,a5,h3,h4,fun j hj => same_eq (h5 j hj).1,fun j hj => same_eq (h5 j hj).2,fun i hi => same_eq (h6 i hi),
    fun i hi => ?_,fun i hi => same_eq (h7 i hi).2.1,fun i hi hia => ?_,fun k hk => same_eq (h10 k hk)⟩
  · rw [same_eq (h7 i hi).1]
    by_cases h : i < D.a
    · rw [if_pos h,Nat.blt_eq.mpr h]; rfl
    · have : Nat.blt i D.a = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact h
      rw [if_neg h,this]; rfl
  · rcases (h7 i hi).2.2 with a3 | a3
    · omega
    · exact same_eq a3

theorem cols_len : (acols N J UB).length = 3*rs.length ∧ (acols N m UP).length = 3*J := by
  rw [← S.base.ub,← S.base.up]
  simp only [acols,ucols,List.length_append,List.length_map,List.length_range]; omega

/-- Zerlegung einer Hebung. -/
theorem Sp.split {s : Seq} (hs : Zr E.md m (lin (acols N m UP) s)) :
    ∃ u r : Seq, Zr E.md J (lin D.zs u + lin (acols N J UB) r - s) := by
  have F := S.spec
  have hC := killsS_lin E.lt hs D.C F.C
  have hK := killsK_lin E.lt hs D.K F.K
  -- gerade Koordinaten
  have hev (i : ℕ) : lin D.E s i + lin D.E s i = 0 := by
    have := congrFun hK i
    rw [linS_lin,(cols_len S).2,Pi.zero_apply] at this
    rw [← this,lin,F.E,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← F.even j (Finset.mem_range.mp hj),row_twice,← mul_add]; rfl
  obtain ⟨c,hc⟩ : ∃ c : Seq, ∀ i, lin D.E s i = 2 * c i := by
    have : ∀ x : ZMod 4, x + x = 0 → ∃ y, x = 2*y := by decide
    choose c hc using fun i => this _ (hev i)
    exact ⟨c,hc⟩
  have key : Zr E.md J (lin D.zs (lin D.P s) + lin (acols N J UB) (lin D.R s) + linS D.C (lin (acols N m UP) s) + lin D.H (lin D.E s) -
      ∑ j ∈ Finset.range (3*J), fun i => s j * row (2^j,0) i) := by
    have e : lin D.zs (lin D.P s) + lin (acols N J UB) (lin D.R s) + linS D.C (lin (acols N m UP) s) + lin D.H (lin D.E s) -
        ∑ j ∈ Finset.range (3*J), (fun i => s j * row (2^j,0) i) = ∑ j ∈ Finset.range (3*J), fun i => s j * (row (plus (plus (plus
          (comb D.zs (D.P.getD j (0,0)).1 (D.P.getD j (0,0)).2) (comb (acols N J UB) (D.R.getD j (0,0)).1 (D.R.getD j (0,0)).2))
          (combS D.C ((acols N m UP).getD j (0,0)))) (comb D.H (D.E.getD j (0,0)).1 (D.E.getD j (0,0)).2)) - row (2^j,0)) i := by
      funext i
      simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
      rw [lin_lin,lin_lin,linS_lin,lin_lin,F.P,F.R,F.E,(cols_len S).2,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [row_plus,Pi.add_apply]; ring
    rw [e]
    refine Zr.sum _ _ fun j hj p hp k hk => ?_
    have := seen_zr E.lt (F.one j (Finset.mem_range.mp hj)) p hp k hk
    rw [mul_left_comm,this,mul_zero]
  have hH : Zr E.md J (lin D.zs (lin D.W c) + lin (acols N J UB) (lin D.V c) - lin D.H (lin D.E s)) := by
    have e : lin D.zs (lin D.W c) + lin (acols N J UB) (lin D.V c) - lin D.H (lin D.E s) = ∑ j ∈ Finset.range D.H.length, fun i => c j *
        (row (plus (comb D.zs (D.W.getD j (0,0)).1 (D.W.getD j (0,0)).2) (comb (acols N J UB) (D.V.getD j (0,0)).1 (D.V.getD j (0,0)).2)) -
          row (twice (D.H.getD j (0,0)))) i := by
      funext i
      simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
      rw [lin_lin,lin_lin,F.W,F.V]
      conv_lhs => rw [lin.eq_def D.H]
      rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc]
      simp only [row_plus,row_twice,Pi.add_apply]; ring
    rw [e]
    refine Zr.sum _ _ fun j hj p hp k hk => ?_
    have := seen_zr E.lt (F.dbl j (Finset.mem_range.mp hj)) p hp k hk
    rw [mul_left_comm,this,mul_zero]
  refine ⟨lin D.P s + lin D.W c,lin D.R s + lin D.V c,fun p hp j hj => ?_⟩
  have a1 := key p hp j hj
  have a2 := hC p hp j hj
  have a4 := hH p hp j hj
  have hi : J*p+j < 3*J := by
    have : J*p ≤ J*2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have a3 : (∑ j ∈ Finset.range (3*J), fun i => s j * row (2^j,0) i) (J*p+j) = s (J*p+j) := by
    rw [Finset.sum_apply,Finset.sum_eq_single (J*p+j)]
    · rw [row_unit]; simp
    · intro k _ hk; rw [row_unit,if_neg (Ne.symm hk),mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr hi) hn
  rw [Pi.sub_apply,a3] at a1
  rw [lin_add,lin_add]
  simp only [Pi.sub_apply,Pi.add_apply] at a1 a4 ⊢
  calc _ = wt (E.md p) * (lin D.zs (lin D.P s) (J*p+j) + lin (acols N J UB) (lin D.R s) (J*p+j) + linS D.C (lin (acols N m UP) s) (J*p+j) +
        lin D.H (lin D.E s) (J*p+j) - s (J*p+j)) - wt (E.md p) * linS D.C (lin (acols N m UP) s) (J*p+j) +
        wt (E.md p) * (lin D.zs (lin D.W c) (J*p+j) + lin (acols N J UB) (lin D.V c) (J*p+j) - lin D.H (lin D.E s) (J*p+j)) := by ring
    _ = 0 := by rw [a1,a2,a4]; ring

omit S in
variable (E φ rs xs J) in
def Basis (zs : List Vec) (c : ℕ → cocycles φ) : Prop :=
  ∀ j < zs.length, Normal rs.length xs (c j) ∧ Lift E J (row (zs.getD j (0,0))) (tl rs xs (c j))

theorem Sp.basis : ∃ c, Basis E φ rs xs J D.zs c := by
  have F := S.spec
  have h : ∀ j, ∃ f : cocycles φ, j < D.zs.length → Normal rs.length xs f ∧ Lift E J (row (D.zs.getD j (0,0))) (tl rs xs f) := by
    intro j
    by_cases hj : j < D.zs.length
    · have h8 := F.ker j hj
      obtain ⟨f,h9⟩ := S.real (row (D.zs.getD j (0,0))) (by
        have := seen_zr E.lt (h8.trans (seen_zero _ _).symm)
        rwa [row_zero,sub_zero,row_comb] at this)
      exact ⟨f,fun _ => h9⟩
    · exact ⟨0,fun h => absurd h hj⟩
  choose c hc using h
  exact ⟨c,hc⟩

theorem Basis.value {zs : List Vec} {c : ℕ → cocycles φ} (hc : Basis E φ rs xs J zs c) (s : Seq) :
    Lift E J (lin zs s) (tl rs xs (∑ j ∈ Finset.range zs.length, (s j).val • c j)) := by
  have hE := S.gen
  have h : ∀ n ≤ zs.length, Lift E J (fun i => ∑ j ∈ Finset.range n, s j * row (zs.getD j (0,0)) i)
      (tlHom rs xs φ (∑ j ∈ Finset.range n, (s j).val • c j)) := by
    intro n hn
    induction n with
    | zero => intro j _; simp [pr_zero]
    | succ n ih =>
      have h1 := Lift.add hE (ih (by omega)) (Lift.mul hE (hc n (by omega)).2 (s n))
      simp only [Finset.sum_range_succ,map_add,map_nsmul]
      exact h1
  exact h _ le_rfl

omit S in
theorem class_val (c : ℕ → cocycles φ) (n : ℕ) (u : Vec) :
    valM n (fun j => (QuotientAddGroup.mk (c j) : Classes φ)) u =
      QuotientAddGroup.mk (∑ j ∈ Finset.range n, (row u j).val • c j) := by
  change _ = QuotientAddGroup.mk' (edges φ) _
  rw [map_sum,valM]
  exact Finset.sum_congr rfl fun j _ => (map_nsmul (QuotientAddGroup.mk' (edges φ)) _ _).symm

theorem Sp.class_eq {f g : cocycles φ} {s s' r : Seq} (hf : Lift E J s (tl rs xs f)) (hg : Lift E J s' (tl rs xs g))
    (h : Zr E.md J (s' + lin (acols N J UB) r - s)) : (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk g := by
  obtain ⟨e,he,h1⟩ := S.rand r
  have h2 : (g + e) - f ∈ edges φ := tl_ker S.frame fun j hj => by
    have a1 := Lift.eq S.gen (Lift.add S.gen hg h1) hf h hj
    change tlHom rs xs φ ((g+e)-f) j = 0
    rw [map_sub,map_add]
    exact sub_eq_zero.mpr a1
  have h3 := sub_mem h2 he
  rw [QuotientAddGroup.eq]
  have e1 : g + e - f - e = -f + g := by abel
  rwa [e1] at h3

omit S in
theorem exists_vec (n : ℕ) (s : Seq) : ∃ u : Vec, ∀ i < n, row u i = s i := by
  refine ⟨(bits ((List.range n).map fun i => decide (s i = 1 ∨ s i = 3)),bits ((List.range n).map fun i => decide (s i = 2 ∨ s i = 3))),
    fun i hi => ?_⟩
  simp only [row,bits_test]
  rw [getD_map _ _ _ (by simpa using hi),getD_map _ _ _ (by simpa using hi)]
  simp only [List.getElem_range]
  generalize s i = x
  revert x; decide

/-- Gewichtete Koordinaten einer Hebung aus Basis und Rand. -/
theorem Sp.coord (u r : Seq) (i : ℕ) (hi : i < D.zs.length) : lin D.L (lin D.zs u + lin (acols N J UB) r) i = nu D.a i * u i := by
  have F := S.spec
  rw [lin_add,Pi.add_apply,lin_lin,lin_lin]
  have h2 : ∑ j ∈ Finset.range (acols N J UB).length, r j * row (comb D.L ((acols N J UB).getD j (0,0)).1 ((acols N J UB).getD j (0,0)).2) i = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [(cols_len S).1] at hk
    rw [F.bnd k (Finset.mem_range.mp hk),row_zero,Pi.zero_apply,mul_zero]
  have h3 (j : ℕ) : row (if j < D.a then (2^j,0) else (0,2^j)) i = if i = j then nu D.a i else 0 := by
    by_cases h : j < D.a
    · rw [if_pos h,row_unit]
      by_cases hj : i = j
      · subst hj; simp [nu,h]
      · simp [hj]
    · rw [if_neg h]
      by_cases hj : i = j
      · subst hj; simp only [row,nu,h,ite_true,ite_false,Nat.testBit_two_pow_self,Nat.zero_testBit]; decide
      · simp only [row,hj,ite_false,Nat.testBit_two_pow_of_ne (Ne.symm hj),Nat.zero_testBit]; decide
  rw [h2,add_zero,Finset.sum_eq_single i]
  · rw [F.diag i hi,h3,if_pos rfl,mul_comm]
  · intro j hj hji
    rw [F.diag j (Finset.mem_range.mp hj),h3,if_neg (Ne.symm hji),mul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr hi) hn

theorem Sp.kills_coord {s s' : Seq} (h : Zr E.md J (s - s')) : lin D.L s = lin D.L s' := by
  have h1 := killsL_lin E.lt S.spec.L h
  change linHom D.L (s-s') = 0 at h1
  rw [map_sub] at h1
  exact sub_eq_zero.mp h1

/-- Verdopplungen der hinteren Basisklassen verschwinden. -/
theorem Sp.two {c : ℕ → cocycles φ} (hc : Basis E φ rs xs J D.zs c) (j : ℕ) (hj : j < D.zs.length) (ha : D.a ≤ j) :
    (QuotientAddGroup.mk (c j) : Classes φ) + QuotientAddGroup.mk (c j) = 0 := by
  have hE := S.gen
  have h9 := seen_zr E.lt (S.spec.two j hj ha)
  have a1 : Lift E J (row (twice (D.zs.getD j (0,0)))) (tl rs xs (c j + c j)) := by
    rw [row_twice,tl_add]; exact Lift.add hE (hc j hj).2 (hc j hj).2
  have a2 : Lift E J 0 (tl rs xs (0 : cocycles φ)) := by
    have e : tl rs xs (0 : cocycles φ) = 0 := (tlHom rs xs φ).map_zero
    rw [e,lift_iff hE]; intro p _ j _; simp
  refine S.class_eq (f := c j + c j) (g := 0) (r := row (D.qs.getD j (0,0))) a1 a2 ?_
  rw [zero_add,← row_comb]; exact h9

omit S in
/-- Gleiche gewichtete Koordinaten, gleicher Wert. -/
theorem val_nu {M : Type} [AddCommGroup M] {n a : ℕ} {F : ℕ → M} (two : ∀ j < n, a ≤ j → F j + F j = 0) {x y : Seq}
    (h : ∀ i < n, nu a i * x i = nu a i * y i) : ∑ j ∈ Finset.range n, (x j).val • F j = ∑ j ∈ Finset.range n, (y j).val • F j := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have h1 := h j hj
  by_cases ha : j < a
  · simp only [nu,ha,ite_true,one_mul] at h1; rw [h1]
  · have h3 := two j hj (not_lt.mp ha)
    have h4 : 3 • F j = F j := by rw [show 3 = 2+1 from rfl,add_nsmul,two_nsmul,h3,zero_add,one_nsmul]
    have h2 : 2 • F j = 0 := by rw [two_nsmul,h3]
    simp only [nu,ha,ite_false] at h1
    have key : ∀ x y : ZMod 4, 2*x = 2*y → x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by decide
    rcases key _ _ h1 with h | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [h]
    · rw [h,h']; change 0 • F j = 2 • F j; rw [h2,zero_nsmul]
    · rw [h,h']; change 2 • F j = 0 • F j; rw [h2,zero_nsmul]
    · rw [h,h']; change 1 • F j = 3 • F j; rw [h4,one_nsmul]
    · rw [h,h']; change 3 • F j = 1 • F j; rw [h4,one_nsmul]

/-- Die Koordinaten L bestimmen die Klasse. -/
theorem Sp.class_of {c : ℕ → cocycles φ} (hc : Basis E φ rs xs J D.zs c) (f : cocycles φ) {s : Seq} (hs : Lift E J s (tl rs xs f)) (u : Vec)
    (hu : ∀ i < D.zs.length, nu D.a i * row u i = lin D.L s i) :
    (QuotientAddGroup.mk f : Classes φ) = valM D.zs.length (fun j => QuotientAddGroup.mk (c j)) u := by
  obtain ⟨v,r,h1⟩ := S.split (S.kills f hs)
  have h2 := hc.value S v
  have h3 := S.class_eq (r := r) hs h2 h1
  rw [h3]
  have e : (QuotientAddGroup.mk (∑ j ∈ Finset.range D.zs.length, (v j).val • c j) : Classes φ) =
      ∑ j ∈ Finset.range D.zs.length, (v j).val • QuotientAddGroup.mk (c j) := by
    change QuotientAddGroup.mk' (edges φ) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_nsmul (QuotientAddGroup.mk' (edges φ)) _ _
  rw [e]
  refine val_nu (S.two hc) fun i hi => ?_
  rw [hu i hi,← S.coord v r i hi,S.kills_coord h1]

theorem Sp.model {c : ℕ → cocycles φ} (hc : Basis E φ rs xs J D.zs c) :
    Model (Classes φ) D.zs.length D.a (fun j => QuotientAddGroup.mk (c j)) := by
  have F := S.spec
  have hE := S.gen
  refine ⟨fun x => ?_,F.le,S.two hc,fun u w h => ?_,fun x => ?_⟩
  · obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
    have : 4 • f = 0 := by apply Subtype.ext; funext x y; exact O.four _
    change QuotientAddGroup.mk (4 • f) = _
    rw [this]; rfl
  · rw [class_val,class_val,QuotientAddGroup.eq] at h
    obtain ⟨r,hr⟩ := S.rand_conv h
    rw [tl_add] at hr
    have hneg : tl rs xs (-(∑ j ∈ Finset.range D.zs.length, (row u j).val • c j)) =
        -tl rs xs (∑ j ∈ Finset.range D.zs.length, (row u j).val • c j) := (tlHom rs xs φ).map_neg _
    rw [hneg] at hr
    have h8 := Lift.zr hE hr (Lift.add hE (Lift.neg hE (hc.value S (row u))) (hc.value S (row w)))
    have h9 := S.kills_coord h8
    have h10 (i : ℕ) (hi : i < D.zs.length) : nu D.a i * row u i = nu D.a i * row w i := by
      have a1 := congrFun h9 i
      have b0 := S.coord 0 r i hi
      have z0 : lin D.zs 0 = 0 := (linHom D.zs).map_zero
      have z1 : lin (acols N J UB) 0 = 0 := (linHom (acols N J UB)).map_zero
      rw [z0,zero_add,Pi.zero_apply,mul_zero] at b0
      have b1 := S.coord (row u) 0 i hi
      have b2 := S.coord (row w) 0 i hi
      rw [z1,add_zero] at b1 b2
      rw [b0] at a1
      change 0 = linHom D.L _ i at a1
      rw [map_add,map_neg] at a1
      change 0 = - lin D.L (lin D.zs (row u)) i + lin D.L (lin D.zs (row w)) i at a1
      rw [b1,b2] at a1
      exact neg_add_eq_zero.mp a1.symm
    intro K hK
    by_cases hn : K < D.zs.length
    · rw [tb_lo hn,tb_lo hn]
      have := h10 K hn
      revert this
      simp only [nu,row]
      split <;> cases u.1.testBit K <;> cases u.2.testBit K <;> cases w.1.testBit K <;> cases w.2.testBit K <;> decide
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      rw [tb_hi,tb_hi]
      have hj : j < D.a := by omega
      have := h10 j (hj.trans_le F.le)
      revert this
      simp only [nu,row,hj,ite_true]
      cases u.1.testBit j <;> cases u.2.testBit j <;> cases w.1.testBit j <;> cases w.2.testBit j <;> decide
  · obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨s,hs⟩ := exists_lift hE J (tl rs xs f)
    obtain ⟨v,r,h1⟩ := S.split (S.kills f hs)
    obtain ⟨u,hu⟩ := exists_vec D.zs.length v
    refine ⟨u,(S.class_of hc f hs u fun i hi => ?_).symm⟩
    rw [hu i hi,← S.coord v r i hi,S.kills_coord h1]

/-- Prüfung einer Matrix: UM sind die Bitspalten des Automorphismus, B die Matrix auf A. -/
def turnOk (N : Act) (J : ℕ) (D : Dat) (UM : List UC) (B : ℕ → ℕ → ℕ) (T : List Vec) : Bool :=
  let M := acols N J UM
  Nat.beq T.length D.zs.length && (List.range D.zs.length).all fun j =>
    let z := D.zs.getD j (0,0); let w := outV B J (comb M z.1 z.2)
    same (trimV D.zs.length D.zs.length (comb D.L w.1 w.2)) (sc D.zs.length D.a (T.getD j (0,0)))

/-- Bitspalten eines Automorphismus, geprüft. -/
structure Turn1 (rs : Code) (gs ns : List ℕ) (J : ℕ) (UM : List UC) : Prop where
  bound : ∀ n ∈ ns, n < 2^rs.length
  same : (sides (smul (withTails one rs gs 0)) rs (ns.map fun m => (((0,0),0),m))).all Same = true
  len : (moveForms rs gs ns).length = J
  um : ucols J (moveForms rs gs ns) = UM

theorem Sp.acts {c : ℕ → cocycles φ} (hc : Basis E φ rs xs J D.zs c) (g : pairs φ) (ns : List ℕ) (β : A →+ A) (B : ℕ → ℕ → ℕ)
    (UM : List UC) (T : List Vec) (hB : FitsOut E β B) (hβ : ∀ a, g.val.2 a = β a)
    (hg : xs.map g.val.1.symm = ns.map (PC.word xs)) (hU : Turn1 rs gs ns J UM) (h : turnOk N J D UM B T = true) :
    Acts D.zs.length (fun j => (QuotientAddGroup.mk (c j) : Classes φ)) T g := by
  simp only [turnOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
  refine ⟨h.1,fun j hj => ?_⟩
  have h1 := same_eq (h.2 j hj)
  change QuotientAddGroup.mk (g • c j) = _
  have h3 := lift_list S.fits (hc j hj).2 (moveForms rs gs ns)
  rw [hU.len,hU.um] at h3
  have h4 : Lift E J (row (comb (acols N J UM) (D.zs.getD j (0,0)).1 (D.zs.getD j (0,0)).2))
      (listVal O J (tl rs xs (c j)) (moveForms rs gs ns)) := by rw [row_comb]; exact h3
  have h5 := lift_out S.gen.four hB h4
  have h6 : Lift E J (row (outV B J (comb (acols N J UM) (D.zs.getD j (0,0)).1 (D.zs.getD j (0,0)).2))) (tl rs xs (g • c j)) := by
    intro k hk
    rw [h5 k hk,S.frame.move (hc j hj).1 g ns hU.bound hg (List.all_eq_true.mp hU.same) k,hβ]; rfl
  refine S.class_of hc _ h6 _ fun i hi => ?_
  rw [← row_sc _ _ _ hi,← h1,← row_comb]
  simp [row,trimV,Nat.testBit_mod_two_pow,hi]

end Model

end Gruppen2048.Fifth.Sym
