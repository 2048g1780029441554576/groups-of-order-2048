module

public import Gruppen2048.FifthVec
public import Gruppen2048.FifthWalk
public import Gruppen2048.FifthFixTail

/-! Relatorwerte als Vektoren über ℤ/4: Formenlisten als Matrizen und das Modul aller Relatorwerte. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Ext Descent

/-- Matrix (Zeilen = Bilder der Einheitsvektoren) mal Folge. -/
def lin (T : List Vec) (x : Seq) : Seq := fun i => ∑ j ∈ Finset.range T.length, x j * row (T.getD j (0,0)) i

theorem lin_add (T : List Vec) (x y : Seq) : lin T (x+y) = lin T x + lin T y := by
  funext i; simp only [lin,Pi.add_apply,add_mul,Finset.sum_add_distrib]

def linHom (T : List Vec) : Seq →+ Seq where
  toFun := lin T
  map_zero' := by funext i; simp [lin]
  map_add' := lin_add T

theorem row_unit (j i : ℕ) : row (2^j,0) i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [row,lift4]
  · simp [row,Nat.testBit_two_pow_of_ne (Ne.symm h),h,lift4]

theorem row_comb : ∀ (T : List Vec) (lo hi : ℕ), row (comb T lo hi) = lin T (row (lo,hi))
  | [],_,_ => by funext i; simp [comb,lin,row,lift4]
  | r::T,lo,hi => by
    have ih := row_comb T (lo >>> 1) (hi >>> 1)
    have hs (j : ℕ) : row (lo >>> 1,hi >>> 1) j = row (lo,hi) (j+1) := by
      simp [row,Nat.testBit_shiftRight,add_comm]
    funext i
    have ih := congrFun ih i
    simp only [lin,hs] at ih
    simp only [lin,List.length_cons,Finset.sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,← ih,comb]
    have h0 : row (lo,hi) 0 = lift4 (lo.testBit 0) (hi.testBit 0) := rfl
    have h2 : row (0,r.1) i = 2 * row r i := by
      rw [show row (0,r.1) i = _ from congrFun (row_twice r) i,Pi.add_apply,two_mul]
    rw [h0]
    cases lo.testBit 0 <;> cases hi.testBit 0 <;>
      simp only [cond_true,cond_false,row_plus,Pi.add_apply,h2,lift4,zero_mul,one_mul,add_zero]
    rw [add_assoc]; congr 1
    have : (3 : ZMod 4) = 1 + 2 := by decide
    rw [this,add_mul,one_mul]

/-! ### Formen als Matrizen -/

def bits : List Bool → ℕ
  | [] => 0
  | b::l => Nat.bit b (bits l)

theorem bits_test : ∀ (l : List Bool) (i : ℕ), (bits l).testBit i = l.getD i false
  | [],i => by simp [bits]
  | b::l,0 => by simp [bits]
  | b::l,i+1 => by rw [bits,Nat.testBit_bit_succ,bits_test l i]; simp

/-- Spalte c der Formenliste: c < J gehört zu x_c, J+c zu 2y_c. -/
def colX (Ds : List Form) (j : ℕ) : Vec :=
  (bits (Ds.map fun D => D.1.1.testBit j),bits (Ds.map fun D => D.1.2.testBit j))
def colY (Ds : List Form) (j : ℕ) : Vec :=
  (bits (Ds.map (fun D => D.2.testBit j) ++ Ds.map fun D => D.1.1.testBit j),0)
def cols (J : ℕ) (Ds : List Form) : List Vec :=
  (List.range J).map (colX Ds) ++ (List.range J).map (colY Ds)

theorem term_split (F : Form) (j : ℕ) (a : K) :
    (term F j a).1 = a.1 * row F.1 j + dbl a.2 * lift4 (F.2.testBit j) false ∧
    dbl (term F j a).2 = dbl a.2 * lift4 (F.1.1.testBit j) false := by
  have key : ∀ (p q r : Bool) (a : K),
      (((lift4 p q).val • a + if r then Coef.δ a else 0 : K)).1 = a.1 * lift4 p q + dbl a.2 * lift4 r false ∧
      dbl (((lift4 p q).val • a + if r then Coef.δ a else 0 : K)).2 = dbl a.2 * lift4 p false := by decide
  exact key _ _ _ a

theorem getD_map {α β : Type} (l : List α) (g : α → β) (i : ℕ) (hi : i < l.length) (d : β) :
    (l.map g).getD i d = g l[i] := by simp [List.getD_eq_getElem?_getD,hi]

theorem getD_left {α : Type} (l m : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l++m).getD i d = l.getD i d := by simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_right {α : Type} (l m : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l++m).getD i d = m.getD (i-l.length) d := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right h]
theorem getD_out {α : Type} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

/-- Auswertung einer Formenliste ist Matrix mal Vektor. -/
theorem emb_list (J : ℕ) (v : ℕ → K) (Ds : List Form) :
    emb Ds.length (listVal J v Ds) = lin (cols J Ds) (emb J v) := by
  funext i
  have hlen : (cols J Ds).length = J + J := by simp [cols]
  rw [lin,hlen,Finset.sum_range_add]
  have e1 (j : ℕ) (hj : j < J) : (cols J Ds).getD j (0,0) = colX Ds j := by
    simp [cols,List.getD_eq_getElem?_getD,List.getElem?_append_left,hj]
  have e2 (j : ℕ) (hj : j < J) : (cols J Ds).getD (J+j) (0,0) = colY Ds j := by
    simp [cols,List.getD_eq_getElem?_getD,List.getElem?_append_right,hj]
  have v1 (j : ℕ) (hj : j < J) : emb J v j = (v j).1 := by simp [emb,hj]
  have v2 (j : ℕ) (hj : j < J) : emb J v (J+j) = dbl (v j).2 := by
    have h1 : ¬ J+j < J := by omega
    have h2 : J+j < 2*J := by omega
    simp [emb,h2]
  rw [Finset.sum_congr rfl fun j hj => by rw [e1 j (Finset.mem_range.mp hj),v1 j (Finset.mem_range.mp hj)],
    Finset.sum_congr (s₁ := Finset.range J) (f := fun x => emb J v (J+x) * _) rfl fun j hj => by
      rw [e2 j (Finset.mem_range.mp hj),v2 j (Finset.mem_range.mp hj)],← Finset.sum_add_distrib]
  by_cases h1 : i < Ds.length
  · have hv : emb Ds.length (listVal J v Ds) i = (ev J v Ds[i]).1 := by simp [emb,h1,listVal]
    rw [hv,ev,Prod.fst_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(term_split _ _ _).1]
    simp only [row,colX,colY,bits_test,Nat.zero_testBit]
    rw [getD_map _ _ _ h1,getD_map _ _ _ h1,getD_left _ _ _ _ (by simpa using h1),getD_map _ _ _ h1]
  · by_cases h2 : i < 2*Ds.length
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h1)
      have hk : k < Ds.length := by omega
      have hv : emb Ds.length (listVal J v Ds) (Ds.length+k) = dbl (ev J v Ds[k]).2 := by
        simp [emb,h2,listVal,hk]
      rw [hv,ev,Prod.snd_sum,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(term_split _ _ _).2]
      simp only [row,colX,colY,bits_test,Nat.zero_testBit]
      rw [getD_out _ _ _ (by simp),getD_out _ _ _ (by simp),
        getD_right _ _ _ _ (by simp)]
      simp only [List.length_map,Nat.add_sub_cancel_left]
      rw [getD_map _ _ _ hk]
      simp [lift4]
    · have hv : emb Ds.length (listVal J v Ds) i = 0 := by simp [emb,h1,h2]
      rw [hv]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      simp only [row,colX,colY,bits_test,Nat.zero_testBit]
      rw [getD_out _ _ _ (by simpa using not_lt.mp h1),getD_out _ _ _ (by simpa using not_lt.mp h1),
        getD_out _ _ _ (by simp; omega)]
      simp [lift4]

/-! ### Relatorwerte als Homomorphismus -/

variable {Q : Type} [Group Q] {φ : Q →* AddAut K} {rs : Code} {xs : List Q} {gs : List (Bool × Bool)} {J : ℕ}

def TL (rs : Code) (xs : List Q) (J : ℕ) (φ : Q →* AddAut K) : cocycles φ →+ Seq where
  toFun f := emb J (tl rs xs f)
  map_zero' := by
    have h := tl_add rs xs (0 : cocycles φ) 0
    rw [add_zero] at h
    have h0 : tl rs xs (0 : cocycles φ) = 0 := by simpa using h
    funext i; simp [emb,h0]
  map_add' f g := by rw [tl_add,emb_add]

theorem tl_out (F : Frame φ rs xs gs J) (f : cocycles φ) {j : ℕ} (hj : J ≤ j) : tl rs xs f j = 0 := by
  have hc : (relators rs (xs.map (sec f))).length = J := by
    rw [← F.count]; exact relators_length _ _ _ (by simp)
  rw [tl,tlc,sec_list,List.getElem?_eq_none (hc ▸ hj)]; rfl

theorem TL_eq (F : Frame φ rs xs gs J) {f g : cocycles φ} : TL rs xs J φ f = TL rs xs J φ g ↔ tl rs xs f = tl rs xs g :=
  ⟨fun h => emb_injective J (fun _ => tl_out F f) (fun _ => tl_out F g) h,fun h => congrArg (emb J) h⟩

theorem TL_ker (F : Frame φ rs xs gs J) : (TL rs xs J φ).ker ≤ edges φ := by
  intro f hf
  refine edge_of_tl F.bounded F.pres f fun j => ?_
  have h : TL rs xs J φ f = TL rs xs J φ 0 := by rw [map_zero]; exact hf
  have h1 := (TL_eq F).mp h
  have h2 : tl rs xs (0 : cocycles φ) = 0 := by
    have h := tl_add rs xs (0 : cocycles φ) 0
    rw [add_zero] at h; simpa using h
  rw [h1,h2]; rfl

/-- Konsistenz: die Gleichungsmatrix löscht alle Relatorwerte. -/
theorem TL_consistent (F : Frame φ rs xs gs J) (n : ℕ) (ps : List ((Form × ℕ) × (Form × ℕ)))
    (hp : ∀ p ∈ ps, p ∈ triples (smul (withTails one rs gs 0)) n ∧ Same p = true) (f : cocycles φ) :
    lin (cols J (ps.map diff)) (TL rs xs J φ f) = 0 := by
  change lin _ (emb J _) = 0
  rw [← emb_list]
  have : listVal J (tl rs xs f) (ps.map diff) = 0 := by
    funext i
    rw [listVal,List.getElem?_map]
    cases h : ps[i]? with
    | none => rfl
    | some p =>
      obtain ⟨h1,h2⟩ := hp p (List.mem_of_getElem? h)
      exact F.consistent f n h1 h2
  rw [this]; funext i; simp [emb]

end Gruppen2048.Fifth
