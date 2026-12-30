module

public import Gruppen2048.FifthPair

/-! Labels ohne zulässige Klasse: Zertifikat als Linearkombination der Konsistenzgleichungen über ℤ/4. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State

variable {A : Type} [AddCommGroup A] {E : Md A} {O : Op A} {N : Act}

def cellr (N : Act) (p q : ℕ) (F : Form) : Vec :=
  plus (plus (plus (plus (bif Nat.beq p q then F.1 else (0,0)) (smv (N 0 p q) (F.2 >>> (40*0)))) (smv (N 1 p q) (F.2 >>> (40*1))))
    (smv (N 2 p q) (F.2 >>> (40*2)))) (smv (N 3 p q) (F.2 >>> (40*3)))
/-- Zeile: Koordinate q der Form F als Funktional der 3J Koordinaten. -/
def rowF (N : Act) (J q : ℕ) (F : Form) : Vec := join J (chunk J (cellr N 0 q F)) (chunk J (cellr N 1 q F)) (chunk J (cellr N 2 q F))

theorem row_cellr (N : Act) (p q : ℕ) (F : Form) (j : ℕ) : row (cellr N p q F) j = (if p = q then row F.1 j else 0) +
    ∑ k ∈ Finset.range 4, num (N k p q) * lift4 (F.2.testBit (40*k+j)) false := by
  have e : row (bif Nat.beq p q then F.1 else (0,0)) j = if p = q then row F.1 j else 0 := by
    by_cases h : p = q
    · rw [Nat.beq_eq.mpr h,if_pos h]; rfl
    · have : Nat.beq p q = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact h
      rw [this,if_neg h]; simp [row,lift4]
  simp only [cellr,row_plus,Pi.add_apply,row_smv,Nat.testBit_shiftRight,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,e,add_assoc]

/-- Wert eines Funktionals. -/
def fun4 (J : ℕ) (s : Seq) (v : Vec) : ZMod 4 := ∑ i ∈ Finset.range (3*J), s i * row v i

theorem fun4_plus (J : ℕ) (s : Seq) (u v : Vec) : fun4 J s (plus u v) = fun4 J s u + fun4 J s v := by
  simp only [fun4,row_plus,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem fun4_zero (J : ℕ) (s : Seq) : fun4 J s (0,0) = 0 := by simp [fun4,row,lift4]
theorem fun4_twice (J : ℕ) (s : Seq) (u : Vec) : fun4 J s (twice u) = 2 * fun4 J s u := by
  simp only [fun4,row_twice,Pi.add_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem fun4_comb (J : ℕ) (s : Seq) (T : List Vec) (a b : ℕ) (h : ∀ v ∈ T, fun4 J s v = 0) : fun4 J s (comb T a b) = 0 := by
  have e : fun4 J s (comb T a b) = ∑ j ∈ Finset.range T.length, row (a,b) j * fun4 J s (T.getD j (0,0)) := by
    simp only [fun4,row_comb,lin,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,h _ (List.getElem_mem hj),mul_zero]

theorem ev_row (hN : Fits E O N) {J : ℕ} {s : Seq} {t : ℕ → A} (hs : Lift E J s t) (F : Form) :
    E.pr (fun q => fun4 J s (rowF N J q F)) = ev O J t F := by
  have h1 : ∀ j ∈ Finset.range J, term O F j (t j) = E.pr fun q => ∑ p ∈ Finset.range 3, s (J*p+j) * row (cellr N p q F) j := by
    intro j hj
    rw [← hs j (Finset.mem_range.mp hj),pr_term hN]; simp only [row_cellr]
  rw [ev,Finset.sum_congr rfl h1,← pr_sum O.four]
  congr 1; funext q
  rw [fun4,show 3*J = J+(J+J) by ring,Finset.sum_range_add,Finset.sum_range_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowF,row_join,mul_zero,mul_one]
  have h1 : ¬ J+j < J := by omega
  have h2 : J+j < J+J := by omega
  have h3 : J+j-J = j := by omega
  have h4 : ¬ J+(J+j) < J := by omega
  have h5 : ¬ J+(J+j) < J+J := by omega
  have h6 : J+(J+j) < J+(J+J) := by omega
  have h7 : J+(J+j)-J-J = j := by omega
  have h8 : J*2+j = J+(J+j) := by ring
  simp only [hj,h1,h2,h3,h4,h5,h6,h7,h8,ite_true,ite_false,add_assoc]

def scw (m : ℕ) (v : Vec) : Vec := match m with | 0 => (0,0) | 1 => twice v | _ => v
theorem fun4_scw (J : ℕ) (s : Seq) (m : ℕ) (v : Vec) : fun4 J s (scw m v) = wt m * fun4 J s v := by
  match m with
  | 0 => rw [scw,fun4_zero,wt,zero_mul]
  | 1 => rw [scw,fun4_twice,wt]
  | n+2 => rw [scw,wt,one_mul] <;> (intro h; omega)

/-- Konsistenz- und Probenformen eines Kerns, ausgerechnet. -/
structure Forms (rs : Code) (gs : List ℕ) (c : ℕ) (us : List ℕ) (CF AF : List Form) : Prop where
  cf : (allConds (withTails one rs gs 0)).map diff = CF
  af : (asks rs gs c (c::us)).map (fun p => diff p.2) = AF

/-- Zertifikat: benutzte Gleichungen 3i+q, Gewichte je Probe, Bezugsprobe. k0 = none: ν-Proben zu x_c verschwinden. -/
structure Cert where
  ix : List ℕ
  ws : List Vec
  k0 : Option ℕ

def zrow : Form := ((0,0),0)
def certRows (N : Act) (md : ℕ → ℕ) (J w pm : ℕ) (CF AF : List Form) (ix : List ℕ) : List Vec :=
  ix.map (fun n => scw (md (n%3)) (rowF N J (n%3) (CF.getD (n/3) zrow))) ++ (List.range w).map fun l => twice (rowF N J pm (AF.getD l zrow))
def certOk (N : Act) (md : ℕ → ℕ) (J w L e pm pn : ℕ) (CF AF : List Form) (z : Cert) : Bool :=
  let S := certRows N md J w pm CF AF z.ix
  match z.k0 with
  | none => (List.range w).all fun k => let u := z.ws.getD k (0,0); same (comb S u.1 u.2) (twice (rowF N J pn (AF.getD k zrow)))
  | some k0 => Nat.blt k0 L && (List.range L).all fun k => let u := z.ws.getD k (0,0)
      same (comb S u.1 u.2) (plus (twice (rowF N J pm (AF.getD k zrow))) (bif e.testBit k then twice (rowF N J pm (AF.getD k0 zrow)) else (0,0)))

variable {Q : Type} [Group Q] {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs : List ℕ} {J m : ℕ} {UP UB : List UC} {μ ν : A →+ ZMod 2}

theorem dead (hE : E.Ok) (F : Frame O φ rs xs gs J) (hN : Fits E O N) (B1 : Base1 rs gs J m UP UB) (T : Tri φ μ ν) {c L e pm pn : ℕ} {us : List ℕ} {UA : List UC}
    (H : Base2 rs gs J c us L e UA) (B : Base Q (PC.word xs (2^c)) {x | ∃ u ∈ c::us, x = PC.word xs (2^u)} {x | x ∈ xs})
    (hpm : Reads E μ pm) (hpn : Reads E ν pn) {CF AF : List Form} (hF : Forms rs gs c us CF AF) (z : Cert)
    (h : certOk N E.md J (rs.length+1) L e pm pn CF AF z = true) (f : cocycles φ) : ¬ Adm f μ ν := by
  intro hf
  obtain ⟨s,hs⟩ := exists_lift hE J (tl rs xs f)
  set As := asks rs gs c (c::us) with hAs
  have two : ∀ x : ZMod 4, psi x = 0 ↔ 2*x = 0 := by decide
  -- Werte der Proben
  have val (η : A →+ ZMod 2) (p : ℕ) (hp : Reads E η p) (G : Form) : η (ev O J (tl rs xs f) G) = psi (fun4 J s (rowF N J p G)) := by
    rw [← ev_row hN hs,hp.2]
  have hAF (k : ℕ) (hk : k < As.length) : AF.getD k zrow = diff As[k].2 := by
    rw [← hF.af,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk]; rfl
  let M (k : ℕ) : ZMod 2 := psi (fun4 J s (rowF N J pm (AF.getD k zrow)))
  let V (k : ℕ) : ZMod 2 := psi (fun4 J s (rowF N J pn (AF.getD k zrow)))
  let mk (f : ℕ → ZMod 2) : ℕ := bits ((List.range L).map fun k => decide (f k ≠ 0))
  have hmk (f : ℕ → ZMod 2) (k : ℕ) (hk : k < L) : (mk f).testBit k = true ↔ f k ≠ 0 := by
    rw [bits_test,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hk]; simp
  have key := (adm_asks F T H.low B f H.same H.flat e (mk M) (mk V)
    (fun k hk => by rw [hmk _ _ (H.len ▸ hk),val μ pm hpm,← hAF k hk])
    (fun k hk _ => by rw [hmk _ _ (H.len ▸ hk),val ν pn hpn,← hAF k hk])
    (fun k hk => by rw [← H.ex,bits_test,getD_map _ _ _ hk])).mp hf
  rw [H.len] at key
  simp only [goodRaw,Bool.and_eq_true] at key
  obtain ⟨k1,k2,k3,k4⟩ := key
  have hz (x n : ℕ) : (!Nat.beq (x % 2^n) 0) = true ↔ ∃ k < n, x.testBit k = true := by
    have := low_ne x 0 n; simpa using this
  -- m verschwindet auf den ersten Proben
  have hwL : rs.length+1 ≤ L := by
    rw [← H.len,asks,List.flatMap_cons,List.length_append,List.length_map,List.length_range]; omega
  have m0 (k : ℕ) (hk : k < rs.length+1) : M k = 0 := by
    by_contra hn
    have h1 := (hz (mk M) (rs.length+1)).mpr ⟨k,hk,(hmk M k (hk.trans_le hwL)).mpr hn⟩
    rw [k1] at h1; cases h1
  have rows : ∀ v ∈ certRows N E.md J (rs.length+1) pm CF AF z.ix, fun4 J s v = 0 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hv
      rw [fun4_scw]
      have hc : ev O J (tl rs xs f) (CF.getD (n/3) zrow) = 0 := by
        rw [← hF.cf,List.getD_eq_getElem?_getD,List.getElem?_map]
        cases hg : (allConds (withTails one rs gs 0))[n/3]? with
        | none => exact ev_zero _ _ _
        | some p =>
          have hp := List.mem_of_getElem? hg
          exact F.conds f hp (List.all_eq_true.mp B1.same p hp)
      exact (hE.ker _).mp ((ev_row hN hs _).trans hc) (n%3) (Nat.mod_lt _ (by decide))
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      rw [fun4_twice]; exact (two _).mp (m0 l (List.mem_range.mp hl))
  rw [certOk] at h
  cases hk0 : z.k0 with
  | none =>
    rw [hk0] at h
    simp only [List.all_eq_true,List.mem_range] at h
    obtain ⟨k,hk,hb⟩ := (hz _ _).mp k2
    refine (hmk V k (hk.trans_le hwL)).mp hb ((two _).mpr ?_)
    have := congrArg (fun4 J s) (same_eq (h k hk))
    rw [fun4_comb _ _ _ _ _ rows,fun4_twice] at this; exact this.symm
  | some k0 =>
    rw [hk0] at h
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.blt_eq] at h
    obtain ⟨hk0L,h⟩ := h
    have rel (k : ℕ) (hk : k < L) : M k = if e.testBit k then M k0 else 0 := by
      have := congrArg (fun4 J s) (same_eq (h k hk))
      rw [fun4_comb _ _ _ _ _ rows,fun4_plus,fun4_twice] at this
      change psi _ = if _ then psi _ else 0
      revert this
      generalize fun4 J s (rowF N J pm (AF.getD k zrow)) = x
      cases e.testBit k
      · rw [cond_false,fun4_zero]; simp only [Bool.false_eq_true,ite_false]; revert x; decide
      · rw [cond_true,fun4_twice]; simp only [ite_true]
        generalize fun4 J s (rowF N J pm (AF.getD k0 zrow)) = y
        revert x y; decide
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (M k0) with h0 | h1
    · obtain ⟨k,hk,hb⟩ := (hz _ _).mp k3
      exact (hmk M k hk).mp hb (by rw [rel k hk,h0,ite_self])
    · obtain ⟨k,hk,hb⟩ := (low_ne _ _ _).mp k4
      apply hb
      have := hmk M k hk
      rw [rel k hk,h1] at this
      cases he : e.testBit k
      · rw [he] at this; simpa using this
      · rw [he] at this; simpa using this

end Gruppen2048.Fifth.Sym
