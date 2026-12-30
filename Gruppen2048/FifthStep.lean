module

public import Gruppen2048.FifthState

/-! Ein Schritt des Abstiegs: die oberste Schicht der Ordnung zwei wird abgetragen. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent

theorem plus_bit (u w : Vec) : (plus u w).1.testBit 0 = (u.1.testBit 0 ^^ w.1.testBit 0) := Nat.testBit_xor ..

/-- Größe nach einem Schritt. -/
def nextN (N a : ℕ) : ℕ := match a with | 0 => N | _+1 => N+1
def nextA (a : ℕ) : ℕ := a - 1

/-- Vektor mit geradem ersten Bit in der neuen Basis f₁,…,f_N,(2f₀). -/
def down (N a : ℕ) (u : Vec) : Vec := match a with
  | 0 => ((u.1 >>> 1) % 2^N,0)
  | A+1 => ((u.1 >>> 1) % 2^N ^^^ (bif u.2.testBit 0 then 2^N else 0),(u.2 >>> 1) % 2^A)

def kid (N a : ℕ) (e : Elt) : Elt :=
  (match a with | 0 => e.1.tail.map (down N a) | _+1 => e.1.tail.map (down N a) ++ [down N a (0,(e.1.headD (0,0)).1)],down N a e.2)

/-- Die Zeilen achten die oberste Schicht. -/
def topOk (N : ℕ) (e : Elt) : Bool := match e.1 with
  | [] => false
  | r::rs => (r.1.testBit 0 && Nat.beq rs.length N) && rs.all fun r => !r.1.testBit 0

section

variable {M : Type} [AddCommGroup M] {N a : ℕ} {f : ℕ → M}

/-- Die Untergruppe der Vektoren mit geradem ersten Bit. -/
def F1 (hM : Model M (N+1) a f) : AddSubgroup M where
  carrier := {x | ∃ u : Vec, valM (N+1) f u = x ∧ u.1.testBit 0 = false}
  zero_mem' := ⟨(0,0),valM_zero,by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl,hu⟩ ⟨w,rfl,hw⟩
    exact ⟨plus u w,valM_plus hM.four u w,by rw [plus_bit,hu,hw]; rfl⟩
  neg_mem' := by
    rintro _ ⟨u,rfl,hu⟩
    exact ⟨minus u,valM_minus hM.four u,hu⟩

theorem mem_F1 (hM : Model M (N+1) a f) (u : Vec) : valM (N+1) f u ∈ F1 hM ↔ u.1.testBit 0 = false := by
  constructor
  · rintro ⟨w,hw,h⟩
    have := hM.inj w u hw 0 (by omega)
    rw [tb_lo (Nat.zero_lt_succ N),tb_lo (Nat.zero_lt_succ N)] at this
    rw [← this]; exact h
  · exact fun h => ⟨u,rfl,h⟩

theorem F1_dich (hM : Model M (N+1) a f) (x : M) : x ∈ F1 hM ∨ x - f 0 ∈ F1 hM := by
  obtain ⟨u,rfl⟩ := hM.surj x
  cases h : u.1.testBit 0
  · exact .inl ⟨u,rfl,h⟩
  · refine .inr ⟨plus u (minus (2^0,0)),?_,by rw [plus_bit,h]; rfl⟩
    rw [valM_plus hM.four,valM_minus hM.four,valM_unit (Nat.zero_lt_succ N),sub_eq_add_neg]

theorem f0_out (hM : Model M (N+1) a f) : f 0 ∉ F1 hM := by
  rw [← valM_unit (f := f) (Nat.zero_lt_succ N),mem_F1]; simp

theorem fj_mem (hM : Model M (N+1) a f) {j : ℕ} (hj : j < N) : f (j+1) ∈ F1 hM := by
  rw [← valM_unit (f := f) (Nat.succ_lt_succ hj),mem_F1]
  rw [Nat.testBit_two_pow_of_ne (by omega)]

theorem two_mem (hM : Model M (N+1) a f) (x : M) : x + x ∈ F1 hM := by
  obtain ⟨u,rfl⟩ := hM.surj x
  rw [← valM_twice hM.four]; exact ⟨_,rfl,by simp⟩

/-- Basis der Untergruppe. -/
def subf (hM : Model M (N+1) a f) (j : ℕ) : F1 hM :=
  if h : j < N then ⟨f (j+1),fj_mem hM h⟩ else ⟨f 0 + f 0,two_mem hM _⟩

theorem val_sub (hM : Model M (N+1) a f) (n : ℕ) (u : Vec) :
    (valM n (subf hM) u).1 = ∑ j ∈ Finset.range n, (row u j).val • (subf hM j).1 := by
  rw [valM]; exact map_sum (F1 hM).subtype _ _

theorem lift_order2 {x : M} (h : x + x = 0) : ∀ b c d, (lift4 b c).val • x = (lift4 b d).val • x := by
  have h3 : 3 • x = 1 • x := by rw [succ_nsmul,two_smul,h,zero_add,one_smul]
  have h4 : 2 • x = 0 • x := by rw [two_smul,h,zero_smul]
  intro b c d
  cases b <;> cases c <;> cases d <;> first | rfl | exact h3 | exact h3.symm | exact h4 | exact h4.symm

theorem four_zero (hM : Model M (N+1) a f) (x : M) : x + x + (x + x) = 0 := by
  have := hM.four x
  rw [← this]; abel

/-- Rechnen in der neuen Basis. -/
theorem val_down (hM : Model M (N+1) a f) (w : Vec) (hw : w.1.testBit 0 = false) :
    (valM (nextN N a) (subf hM) (down N a w)).1 = valM (N+1) f w := by
  rw [val_sub,valM,Finset.sum_range_succ']
  cases a with
  | zero =>
    have h2 := hM.two 0 (Nat.zero_lt_succ N) le_rfl
    have e0 : (row w 0).val • f 0 = 0 := by
      rw [row,hw,lift_order2 h2 false _ false]; simp [lift4]
    rw [e0,add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j < N := Finset.mem_range.mp hj
    rw [subf,dif_pos hj]
    have : (row (down N 0 w) j) = lift4 (w.1.testBit (j+1)) false := by
      simp [row,down,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hj,add_comm]
    rw [this]
    exact lift_order2 (hM.two (j+1) (by omega) (Nat.zero_le _)) _ _ _
  | succ A =>
    change ∑ j ∈ Finset.range (N+1), _ = _
    rw [Finset.sum_range_succ]
    have low (j : ℕ) (hj : j < N) : (down N (A+1) w).1.testBit j = w.1.testBit (j+1) := by
      have : (bif w.2.testBit 0 then 2^N else 0 : ℕ).testBit j = false := by
        cases w.2.testBit 0
        · simp
        · rw [cond_true,Nat.testBit_two_pow_of_ne (by omega)]
      simp only [down,Nat.testBit_xor,this,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,
        Nat.testBit_shiftRight,Bool.xor_false,add_comm]
    have high : (down N (A+1) w).1.testBit N = w.2.testBit 0 := by
      simp only [down,Nat.testBit_xor,Nat.testBit_mod_two_pow,lt_irrefl,decide_false,Bool.false_and,Bool.false_xor]
      cases w.2.testBit 0 <;> simp
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j < N := Finset.mem_range.mp hj
      rw [subf,dif_pos hj]
      by_cases hA : j < A
      · have : row (down N (A+1) w) j = row w (j+1) := by
          rw [row,row,low j hj]
          simp [down,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hA,add_comm]
        rw [this]
      · rw [row,row,low j hj]
        exact lift_order2 (hM.two (j+1) (by omega) (by omega)) _ _ _
    · rw [subf,dif_neg (lt_irrefl N),row,high,row,hw]
      rw [lift_order2 (four_zero hM (f 0)) _ _ false]
      cases w.2.testBit 0
      · simp [lift4]
      · change 1 • (f 0 + f 0) = 2 • f 0
        rw [one_smul,two_smul]

/-- Rückübersetzung. -/
def up (N a : ℕ) (u : Vec) : Vec := match a with
  | 0 => (2*(u.1 % 2^N),0)
  | _+1 => (2*(u.1 % 2^N),2*u.2 + (u.1.testBit N).toNat)

theorem tb_double (m i : ℕ) (b : Bool) : (2*m + b.toNat).testBit i = match i with | 0 => b | i+1 => m.testBit i := by
  cases i with
  | zero => cases b <;> simp [Nat.testBit_zero,Nat.add_mod]
  | succ i =>
    have : (2*m + b.toNat) / 2 = m := by cases b <;> simp <;> omega
    rw [Nat.testBit_succ,this]

theorem up_even (u : Vec) : (up N a u).1.testBit 0 = false := by
  cases a <;> simp [up,Nat.testBit_zero]

theorem up_lo (u : Vec) {j : ℕ} (hj : j < N) : (up N a u).1.testBit (j+1) = u.1.testBit j := by
  have h := tb_double (u.1 % 2^N) (j+1) false
  simp only [Bool.toNat_false,add_zero] at h
  cases a <;> simp only [up,h,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and]

theorem val_up (hM : Model M (N+1) a f) (u : Vec) :
    valM (N+1) f (up N a u) = (valM (nextN N a) (subf hM) u).1 := by
  rw [← val_down hM _ (up_even u),val_sub,val_sub]
  cases a with
  | zero =>
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j < N := Finset.mem_range.mp hj
    have h2 : (subf hM j).1 + (subf hM j).1 = 0 := by
      rw [subf,dif_pos hj]; exact hM.two (j+1) (by omega) (Nat.zero_le _)
    have : (down N 0 (up N 0 u)).1.testBit j = u.1.testBit j := by
      simp only [down,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,Nat.testBit_shiftRight]
      rw [add_comm 1 j]; exact up_lo u hj
    rw [row,row,this]; exact lift_order2 h2 _ _ _
  | succ A =>
    have low (j : ℕ) (hj : j < N) : (down N (A+1) (up N (A+1) u)).1.testBit j = u.1.testBit j := by
      have : (bif (up N (A+1) u).2.testBit 0 then 2^N else 0 : ℕ).testBit j = false := by
        cases (up N (A+1) u).2.testBit 0
        · simp
        · rw [cond_true,Nat.testBit_two_pow_of_ne (by omega)]
      simp only [down,Nat.testBit_xor,this,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,
        Nat.testBit_shiftRight,Bool.xor_false]
      rw [add_comm 1 j]; exact up_lo u hj
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j < N+1 := Finset.mem_range.mp hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · by_cases hA : j < A
      · congr 2
        rw [row,row,low j h]; congr 1
        simp only [down,Nat.testBit_mod_two_pow,hA,decide_true,Bool.true_and,Nat.testBit_shiftRight]
        rw [add_comm 1 j]; exact tb_double u.2 (j+1) _
      · rw [row,row,low j h]
        refine lift_order2 ?_ _ _ _
        rw [subf,dif_pos h]; exact hM.two (j+1) (by omega) (by omega)
    · have : (down j (A+1) (up j (A+1) u)).1.testBit j = u.1.testBit j := by
        have h0 : (up j (A+1) u).2.testBit 0 = u.1.testBit j := tb_double u.2 0 _
        simp only [down,Nat.testBit_xor,Nat.testBit_mod_two_pow,lt_irrefl,decide_false,Bool.false_and,Bool.false_xor,h0]
        cases u.1.testBit j <;> simp
      rw [row,row,this]
      refine lift_order2 ?_ _ _ _
      rw [subf,dif_neg (lt_irrefl j)]; exact four_zero hM _

theorem sub_model (hM : Model M (N+1) a f) : Model (F1 hM) (nextN N a) (nextA a) (subf hM) where
  four x := Subtype.ext (hM.four x.1)
  le := by have := hM.le; cases a <;> simp [nextN,nextA] at * ; omega
  two j hj ha := by
    refine Subtype.ext ?_
    change (subf hM j).1 + (subf hM j).1 = 0
    by_cases h : j < N
    · rw [subf,dif_pos h]; exact hM.two (j+1) (by omega) (by simp only [nextA] at ha; omega)
    · rw [subf,dif_neg h]; exact four_zero hM _
  inj u w h L hL := by
    have h1 := congrArg Subtype.val h
    rw [← val_up,← val_up] at h1
    have h2 := hM.inj _ _ h1
    cases a with
    | zero =>
      have hL : L < N := hL
      have h3 := h2 (L+1) (by omega)
      rw [tb_lo (by omega),tb_lo (by omega),up_lo _ hL,up_lo _ hL] at h3
      change tb N L u = tb N L w
      rw [tb_lo hL,tb_lo hL]; exact h3
    | succ A =>
      have hL : L < N+1+A := hL
      change tb (N+1) L u = tb (N+1) L w
      by_cases hN : L < N
      · have h3 := h2 (L+1) (by omega)
        rw [tb_lo (by omega),tb_lo (by omega),up_lo _ hN,up_lo _ hN] at h3
        rw [tb_lo (by omega),tb_lo (by omega)]; exact h3
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hN)
        have h3 := h2 (N+1+j) (by omega)
        rw [tb_hi,tb_hi] at h3
        simp only [up] at h3
        rw [tb_double,tb_double] at h3
        cases j with
        | zero => rw [tb_lo (by omega),tb_lo (by omega)]; exact h3
        | succ j =>
          rw [show N+(j+1) = N+1+j from by omega,tb_hi,tb_hi]; exact h3
  surj x := by
    obtain ⟨u,hu,h⟩ := x.2
    exact ⟨down N a u,Subtype.ext ((val_down hM u h).trans hu)⟩

end

/-! ### Zeilen und Schicht -/

theorem comb_bit : ∀ (T : List Vec) (lo hi : ℕ), (∀ r ∈ T, r.1.testBit 0 = false) → (Descent.comb T lo hi).1.testBit 0 = false
  | [],_,_,_ => by simp [Descent.comb]
  | r::T,lo,hi,h => by
    have ih := comb_bit T (lo >>> 1) (hi >>> 1) fun r hr => h r (List.mem_cons_of_mem _ hr)
    have h0 := h r List.mem_cons_self
    rw [Descent.comb]
    cases lo.testBit 0 <;> cases hi.testBit 0 <;> simp only [Bool.cond_true,Bool.cond_false,plus_bit,ih,h0,Nat.zero_testBit] <;> rfl

theorem topOk_spec {N : ℕ} {e : Elt} (h : topOk N e = true) : ∃ r rs, e.1 = r::rs ∧ r.1.testBit 0 = true ∧ rs.length = N ∧
    ∀ r ∈ rs, r.1.testBit 0 = false := by
  obtain ⟨T,v⟩ := e
  cases T with
  | nil => exact absurd h Bool.false_ne_true
  | cons r rs =>
    simp only [topOk,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h
    exact ⟨r,rs,rfl,h.1.1,Nat.eq_of_beq_eq_true h.1.2,h.2⟩

section

variable {Γ X M : Type} [Group Γ] [MulAction Γ X] [AddCommGroup M] {N a : ℕ} {f : ℕ → M} {q : M → X} {e : Elt} {g : Γ}

theorem layer_map (hM : Model M (N+1) a f) (h : topOk N e = true) (θ : M →+ M) (hl : e.1.length = N+1)
    (hθ : ∀ j < N+1, θ (f j) = valM (N+1) f (e.1.getD j (0,0))) :
    (∀ x ∈ F1 hM, θ x ∈ F1 hM) ∧ θ (f 0) - f 0 ∈ F1 hM := by
  obtain ⟨r,rs,h1,h2,h3,h4⟩ := topOk_spec h
  constructor
  · rintro _ ⟨u,rfl,hu⟩
    rw [lin_val hM θ hl hθ,mem_F1,h1,Descent.comb,hu]
    have := comb_bit rs (u.1 >>> 1) (u.2 >>> 1) h4
    cases u.2.testBit 0 <;> simp only [Bool.cond_true,Bool.cond_false,plus_bit,this,Nat.zero_testBit] <;> rfl
  · rw [hθ 0 (Nat.zero_lt_succ N),h1,List.getD_cons_zero]
    refine (F1_dich hM _).resolve_left fun h => ?_
    rw [mem_F1,h2] at h; exact absurd h (by decide)

/-- Einschränkung auf die Untergruppe, mit Grundpunkt b. -/
theorem Aff.sub (hM : Model M (N+1) a f) (h : topOk N e = true) (hg : Aff (N+1) f q e g) (b : M) (w : Vec)
    (hw : w.1.testBit 0 = false) (hb : ∀ θ : M →+ M, (∀ j < N+1, θ (f j) = valM (N+1) f (e.1.getD j (0,0))) →
      θ b + valM (N+1) f e.2 = valM (N+1) f w + b) :
    Aff (nextN N a) (subf hM) (fun x : F1 hM => q (x.1 + b)) (kid N a (e.1,w)) g := by
  obtain ⟨θ,hl,h1,h2⟩ := hg
  obtain ⟨h3,-⟩ := layer_map hM h θ hl h1
  obtain ⟨r,rs,e1,-,e3,e4⟩ := topOk_spec h
  let η : F1 hM →+ F1 hM := (θ.comp (F1 hM).subtype).codRestrict _ fun x => h3 _ x.2
  have hη (x : F1 hM) : (η x).1 = θ x.1 := rfl
  refine ⟨η,?_,?_,fun x => ?_⟩
  · cases a <;> simp [kid,e1,e3,nextN]
  · intro j hj
    refine Subtype.ext ?_
    rw [hη]
    have hrow (hj' : j < N) : θ (f (j+1)) = (valM (nextN N a) (subf hM) (down N a (rs.getD j (0,0)))).1 := by
      have hjr : j < rs.length := e3 ▸ hj'
      rw [h1 _ (Nat.succ_lt_succ hj'),e1,List.getD_cons_succ,val_down hM]
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjr]; exact e4 _ (List.getElem_mem hjr)
    cases a with
    | zero =>
      have hj' : j < N := hj
      rw [subf,dif_pos hj']
      change θ (f (j+1)) = _
      rw [hrow hj']
      simp [kid,e1,List.getD_eq_getElem?_getD,e3,hj']
    | succ A =>
      by_cases hj' : j < N
      · rw [subf,dif_pos hj']
        change θ (f (j+1)) = _
        rw [hrow hj']
        simp [kid,e1,List.getD_eq_getElem?_getD,List.getElem?_append,e3,hj']
      · have hjN : j = N := by have : j < N+1 := hj; omega
        subst hjN
        rw [subf,dif_neg hj']
        change θ (f 0 + f 0) = _
        have : (kid j (A+1) (e.1,w)).1.getD j (0,0) = down j (A+1) (0,r.1) := by
          simp [kid,e1,List.getD_eq_getElem?_getD,List.getElem?_append,e3]
        rw [this,val_down hM _ (by simp),map_add,h1 0 (Nat.zero_lt_succ _),e1,List.getD_cons_zero,valM_twice hM.four]
  · change g • q (x.1+b) = q ((η x + valM _ _ (down N a w)).1 + b)
    rw [h2,AddSubgroup.coe_add,val_down hM w hw,hη,map_add,add_assoc,hb θ h1,add_assoc]

end

/-! ### Der Schritt -/

def kidsA (N a : ℕ) (es : List Elt) : List Elt := trim (nextN N a) (es.map (kid N a))
def kidsB (N a : ℕ) (es : List Elt) : List Elt := trim (nextN N a) (es.map fun e => kid N a (adv (1,0) e))
def pivot (es : List Elt) : Option Elt × List Elt := red (fun e : Elt => e.2.1.testBit 0) Descent.comp es

theorem topOk_comp {N : ℕ} {e x : Elt} (he : topOk N e = true) (hx : topOk N x = true) : topOk N (Descent.comp e x) = true := by
  obtain ⟨r,rs,e1,e2,e3,e4⟩ := topOk_spec he
  obtain ⟨s,ss,x1,x2,x3,x4⟩ := topOk_spec hx
  have key (u : Vec) : (Descent.comb (r::rs) u.1 u.2).1.testBit 0 = u.1.testBit 0 := by
    have := comb_bit rs (u.1 >>> 1) (u.2 >>> 1) e4
    rw [Descent.comb]
    cases u.1.testBit 0 <;> cases u.2.testBit 0 <;> simp only [Bool.cond_true,Bool.cond_false,plus_bit,this,e2,Nat.zero_testBit] <;> rfl
  simp only [Descent.comp,x1,e1,List.map_cons,topOk,Bool.and_eq_true,List.all_map,List.all_eq_true,Function.comp_apply,
    List.length_map,key,x2,true_and,Bool.not_eq_true']
  exact ⟨by rw [x3]; exact Nat.beq_refl N,x4⟩

theorem step {N a : ℕ} {es : List Elt} (ht : es.all (topOk N) = true) :
    match pivot es with
    | (some _,es') => ∀ c, St (nextN N a) (nextA a) (kidsA N a es') c → St (N+1) a es c
    | (none,es') => ∀ c d, St (nextN N a) (nextA a) (kidsA N a es') c → St (nextN N a) (nextA a) (kidsB N a es') d →
        St (N+1) a es (c+d) := by
  -- gemeinsamer Rahmen
  have main : ∀ (Γ X M : Type) [Group Γ] [MulAction Γ X] [AddCommGroup M] (f : ℕ → M) (hM : Model M (N+1) a f) (q : M → X)
      (hq : Function.Injective q) (gs : List Γ), List.Forall₂ (Aff (N+1) f q) es gs → Half gs →
      (∀ g ∈ gs, g ∈ fixS (Set.range q)) → match pivot es with
      | (some _,es') => ∀ c, St (nextN N a) (nextA a) (kidsA N a es') c → Cnt (cl gs) (Set.range q) c
      | (none,es') => ∀ c d, St (nextN N a) (nextA a) (kidsA N a es') c → St (nextN N a) (nextA a) (kidsB N a es') d →
        Cnt (cl gs) (Set.range q) (c+d) := by
    intro Γ X M _ _ _ f hM q hq gs hr hh hS
    let A : Set X := {x | ∃ m ∈ F1 hM, q m = x}
    let B : Set X := {x | ∃ m ∈ F1 hM, q (m + f 0) = x}
    let S := Set.range q
    have hAS : A ⊆ S := by rintro _ ⟨m,-,rfl⟩; exact ⟨m,rfl⟩
    have hAB : ∀ x ∈ A, x ∉ B := by
      rintro _ ⟨m,hm,rfl⟩ ⟨k,hk,he⟩
      have := hq he
      refine f0_out hM ?_
      have h := sub_mem hm hk
      rwa [← this,add_sub_cancel_left] at h
    have hU : ∀ x, x ∈ S ↔ x ∈ A ∨ x ∈ B := by
      intro x
      constructor
      · rintro ⟨m,rfl⟩
        exact (F1_dich hM m).imp (fun h => ⟨m,h,rfl⟩) fun h => ⟨_,h,by rw [sub_add_cancel]⟩
      · rintro (h | ⟨m,-,rfl⟩)
        · exact hAS h
        · exact ⟨_,rfl⟩
    let W : Subgroup Γ := {
      carrier := {g | g ∈ fixS S ∧ ((∀ x ∈ S, x ∈ A ↔ g•x ∈ A) ∨ (∀ x ∈ S, x ∈ A ↔ g•x ∉ A))}
      one_mem' := ⟨one_mem _,.inl fun x _ => by rw [one_smul]⟩
      mul_mem' := by
        rintro g h ⟨g1,g2⟩ ⟨h1,h2⟩
        refine ⟨mul_mem g1 h1,?_⟩
        have hs (x) (hx : x ∈ S) : h•x ∈ S := (h1 x).mp hx
        rcases g2 with g2 | g2 <;> rcases h2 with h2 | h2
        · exact .inl fun x hx => by rw [mul_smul,h2 x hx,g2 _ (hs x hx)]
        · exact .inr fun x hx => by rw [mul_smul,h2 x hx,g2 _ (hs x hx)]
        · exact .inr fun x hx => by rw [mul_smul,h2 x hx,g2 _ (hs x hx)]
        · exact .inl fun x hx => by rw [mul_smul,h2 x hx,g2 _ (hs x hx),not_not]
      inv_mem' := by
        rintro g ⟨g1,g2⟩
        refine ⟨inv_mem g1,?_⟩
        have hs (x) (hx : x ∈ S) : g⁻¹•x ∈ S := ((fixS S).inv_mem g1 x).mp hx
        rcases g2 with g2 | g2
        · exact .inl fun x hx => by have := g2 _ (hs x hx); rw [smul_inv_smul] at this; exact this.symm
        · exact .inr fun x hx => by have := g2 _ (hs x hx); rw [smul_inv_smul] at this; rw [this,not_not] }
    let K : Subgroup Γ := fixS A
    have affA {e : Elt} {g : Γ} (hg : Aff (N+1) f q e g) (ht : topOk N e = true) (hv : e.2.1.testBit 0 = false) :
        (∀ x ∈ A, g•x ∈ A) ∧ ∀ x ∈ B, g•x ∈ B := by
      obtain ⟨θ,hl,h1,h2⟩ := hg
      obtain ⟨h3,h4⟩ := layer_map hM ht θ hl h1
      have hv' := (mem_F1 hM e.2).mpr hv
      constructor
      · rintro _ ⟨m,hm,rfl⟩; exact ⟨_,add_mem (h3 m hm) hv',(h2 m).symm⟩
      · rintro _ ⟨m,hm,rfl⟩
        refine ⟨θ m + (θ (f 0) - f 0) + valM (N+1) f e.2,add_mem (add_mem (h3 m hm) h4) hv',?_⟩
        rw [h2,map_add]; congr 1; abel
    have affB {e : Elt} {g : Γ} (hg : Aff (N+1) f q e g) (ht : topOk N e = true) (hv : e.2.1.testBit 0 = true) :
        (∀ x ∈ A, g•x ∈ B) ∧ ∀ x ∈ B, g•x ∈ A := by
      obtain ⟨θ,hl,h1,h2⟩ := hg
      obtain ⟨h3,h4⟩ := layer_map hM ht θ hl h1
      have hv' := (F1_dich hM (valM (N+1) f e.2)).resolve_left fun h => by
        rw [mem_F1,hv] at h; exact absurd h (by decide)
      constructor
      · rintro _ ⟨m,hm,rfl⟩
        refine ⟨_,add_mem (h3 m hm) hv',?_⟩
        rw [h2]; congr 1; abel
      · rintro _ ⟨m,hm,rfl⟩
        refine ⟨θ m + (θ (f 0) - f 0) + (valM (N+1) f e.2 - f 0) + (f 0 + f 0),
          add_mem (add_mem (add_mem (h3 m hm) h4) hv') (two_mem hM _),?_⟩
        rw [h2,map_add]; congr 1; abel
    have inA {x : X} (hx : x ∈ S) : x ∈ A ↔ x ∉ B := ⟨hAB x,fun h => ((hU x).mp hx).resolve_right h⟩
    have genW : ∀ {e : Elt} {g : Γ}, Aff (N+1) f q e g → topOk N e = true → g ∈ fixS S →
        g ∈ W ∧ (e.2.1.testBit 0 = false ↔ g ∈ K) := by
      intro e g hg ht hs
      cases hv : e.2.1.testBit 0
      · obtain ⟨h1,h2⟩ := affA hg ht hv
        have h3 : ∀ x ∈ S, x ∈ A ↔ g•x ∈ A := fun x hx => ⟨h1 x,fun h => (inA hx).mpr fun hb => hAB _ h (h2 x hb)⟩
        refine ⟨⟨hs,.inl h3⟩,fun _ x => ?_,fun _ => rfl⟩
        by_cases hx : x ∈ S
        · exact h3 x hx
        · exact ⟨fun h => absurd (hAS h) hx,fun h => absurd ((hs x).mpr (hAS h)) hx⟩
      · obtain ⟨h1,h2⟩ := affB hg ht hv
        have h3 : ∀ x ∈ S, x ∈ A ↔ g•x ∉ A := fun x hx =>
          ⟨fun h ha => hAB _ ha (h1 x h),fun h => (inA hx).mpr fun hb => h (h2 x hb)⟩
        refine ⟨⟨hs,.inr h3⟩,fun h => absurd h (by decide),fun h => ?_⟩
        have h0 : q 0 ∈ A := ⟨0,zero_mem _,rfl⟩
        exact absurd ((h _).mp h0) ((h3 _ (hAS h0)).mp h0)
    have hW : cl gs ≤ W := by
      refine (Subgroup.closure_le _).mpr fun g hg => ?_
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hg
      have hi' : i < es.length := hr.length_eq ▸ hi
      exact (genW (List.forall₂_iff_get.mp hr |>.2 i hi' hi) (List.all_eq_true.mp ht _ (List.getElem_mem hi')) (hS _ hg)).1
    have swapW {g : Γ} (hg : g ∈ W) (hk : g ∉ K) : ∀ x ∈ S, x ∈ A ↔ g•x ∉ A := by
      refine hg.2.resolve_left fun h => hk fun x => ?_
      by_cases hx : x ∈ S
      · exact h x hx
      · exact ⟨fun h => absurd (hAS h) hx,fun h => absurd ((hg.1 x).mpr (hAS h)) hx⟩
    obtain ⟨gs',h1,h2,h3⟩ := red_spec (fun e : Elt => e.2.1.testBit 0) Descent.comp
      (fun e g => Aff (N+1) f q e g ∧ topOk N e = true) W K
      (fun e g he hg => (genW he.1 he.2 hg.1).2)
      (fun e g e' g' _ _ h h' => ⟨h.1.comp hM h'.1,topOk_comp h.2 h'.2⟩)
      (fun g hg h hh hg' hh' x => by
        have sg := swapW hg hg'; have sh := swapW hh hh'
        by_cases hx : x ∈ S
        · rw [mul_smul,sh x hx,sg _ ((hh.1 x).mp hx),not_not]
        · exact ⟨fun k => absurd (hAS k) hx,fun k => absurd (((mul_mem hg.1 hh.1 : g*h ∈ fixS S) x).mpr (hAS k)) hx⟩)
      es gs (List.forall₂_iff_get.mpr ⟨hr.length_eq,fun i h h' =>
        ⟨(List.forall₂_iff_get.mp hr).2 i h h',List.all_eq_true.mp ht _ (List.getElem_mem h)⟩⟩) hh hW
    -- Kinder
    have rA : Set.range (fun x : F1 hM => q (x.1 + 0)) = A := by
      ext x; constructor
      · rintro ⟨m,rfl⟩; exact ⟨m.1,m.2,congrArg q (add_zero _).symm⟩
      · rintro ⟨m,hm,rfl⟩; exact ⟨⟨m,hm⟩,congrArg q (add_zero _)⟩
    have rB : Set.range (fun x : F1 hM => q (x.1 + f 0)) = B := by
      ext x; constructor
      · rintro ⟨m,rfl⟩; exact ⟨m.1,m.2,rfl⟩
      · rintro ⟨m,hm,rfl⟩; exact ⟨⟨m,hm⟩,rfl⟩
    have inj (b : M) : Function.Injective fun x : F1 hM => q (x.1 + b) :=
      fun x y h => Subtype.ext (add_right_cancel (hq h))
    have childA (es' : List Elt) (h1 : List.Forall₂ (fun e g => Aff (N+1) f q e g ∧ topOk N e = true) es' gs') (hK : cl gs' ≤ K)
        (hwS : cl gs' ≤ W) (c : ℕ) (hc : St (nextN N a) (nextA a) (kidsA N a es') c) : Cnt (cl gs') A c := by
      have := hc.trim Γ X (F1 hM) (subf hM) (sub_model hM) (fun x => q (x.1 + 0)) (inj 0) gs' (by
        rw [List.forall₂_map_left_iff]
        refine List.forall₂_iff_get.mpr ⟨h1.length_eq,fun i h h' => ?_⟩
        obtain ⟨ha,hb⟩ := (List.forall₂_iff_get.mp h1).2 i h h'
        have hg : gs'.get ⟨i,h'⟩ ∈ cl gs' := Subgroup.subset_closure (List.getElem_mem h')
        exact ha.sub hM hb 0 (es'.get ⟨i,h⟩).2 ((genW ha hb (hwS hg).1).2.mpr (hK hg)) fun θ _ => by rw [map_zero]; abel) h2
        fun g hg => by rw [rA]; exact hK (Subgroup.subset_closure hg)
      rwa [rA] at this
    rcases hp : pivot es with ⟨_ | x,es'⟩
    · rw [pivot] at hp
      rw [hp] at h1 h3
      obtain ⟨rfl,h3⟩ := h3
      intro c d hc hd
      refine (childA es' h1 h3 hW c hc).union (S₂ := B) ?_ hU hAB fun g hg x hx => (h3 hg x).mp hx
      have := hd.trim Γ X (F1 hM) (subf hM) (sub_model hM) (fun x => q (x.1 + f 0)) (inj _) gs' (by
        rw [List.forall₂_map_left_iff]
        refine List.forall₂_iff_get.mpr ⟨h1.length_eq,fun i h h' => ?_⟩
        obtain ⟨ha,hb⟩ := (List.forall₂_iff_get.mp h1).2 i h h'
        have hg : gs'.get ⟨i,h'⟩ ∈ cl gs' := Subgroup.subset_closure (List.getElem_mem h')
        have hv := (genW ha hb (hW hg).1).2.mpr (h3 hg)
        obtain ⟨θ,hl,k1,k2⟩ := id ha
        have e1 (θ : M →+ M) (k1 : ∀ j < N+1, θ (f j) = valM (N+1) f ((es'.get ⟨i,h⟩).1.getD j (0,0))) :
            valM (N+1) f (adv (1,0) (es'.get ⟨i,h⟩)).2 = valM (N+1) f (es'.get ⟨i,h⟩).2 + (θ (f 0) - f 0) := by
          have hu : valM (N+1) f (1,0) = f 0 := valM_unit (j := 0) (Nat.zero_lt_succ N)
          rw [adv,valM_plus hM.four,valM_plus hM.four,valM_minus hM.four,← lin_val hM θ hl k1 (1,0),hu,sub_eq_add_neg]
        refine Aff.sub (e := es'.get ⟨i,h⟩) hM hb ha (f 0) (adv (1,0) (es'.get ⟨i,h⟩)).2 ?_ fun θ k1 => by rw [e1 θ k1]; abel
        rw [← mem_F1 hM,e1 θ k1]
        exact add_mem ((mem_F1 hM _).mpr hv) (layer_map hM hb θ hl k1).2) h2
        fun g hg x => by
          have hg := Subgroup.subset_closure (k := {x | x ∈ gs'}) hg
          have hs := (hW hg).1
          rw [rB]
          constructor
          · intro hx
            exact ((hU _).mp ((hs x).mp ((hU x).mpr (.inr hx)))).resolve_left fun h => hAB x ((h3 hg x).mpr h) hx
          · intro hx
            exact ((hU _).mp ((hs x).mpr ((hU _).mpr (.inr hx)))).resolve_left fun h => hAB _ ((h3 hg x).mp h) hx
      rwa [rB] at this
    · rw [pivot] at hp
      rw [hp] at h1 h3
      obtain ⟨z,-,hz,hzK,hcl⟩ := h3
      intro c hc
      have h5 := childA es' h1 (hcl.le.trans inf_le_right) ((hcl.le.trans inf_le_left).trans hW) c hc
      rw [hcl] at h5
      refine h5.shrink hAS (fun g hg x hx hgx => ?_) fun y hy => ?_
      · by_contra hk
        exact (swapW (hW hg) hk x (hAS hx)).mp hx hgx
      · by_cases hyA : y ∈ A
        · exact ⟨y,hyA,1,one_mem _,one_smul _ _⟩
        · refine ⟨z⁻¹•y,?_,z,hz,smul_inv_smul z y⟩
          have hzi : z⁻¹•y ∈ S := ((fixS S).inv_mem (hW hz).1 y).mp hy
          refine (swapW (hW hz) hzK _ hzi).mpr ?_
          rwa [smul_inv_smul]
  rcases hp : pivot es with ⟨_ | x,es'⟩
  · intro c d hc hd Γ X M _ _ _ f hM q hq gs hr hh hS
    have := main Γ X M f hM q hq gs hr hh hS
    rw [hp] at this; exact this c d hc hd
  · intro c hc Γ X M _ _ _ f hM q hq gs hr hh hS
    have := main Γ X M f hM q hq gs hr hh hS
    rw [hp] at this; exact this c hc

end Gruppen2048.Fifth.State
