module

public import Gruppen2048.FifthOrbit
public import Gruppen2048.FifthOdd
public import Gruppen2048.FifthTable
public import Gruppen2048.FifthSymSpace

/-! Marken als lineare Abbildung auf dem Modell, Kern der Marke als eigenes Modell, Fasern als affine Räume. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent Sym

/-! ### Marken -/

def mbit (n : ℕ) : ℕ → ZMod 2 := fun i => if n.testBit i then 1 else 0

theorem mbit_inj {k m n : ℕ} (hm : m < 2^k) (hn : n < 2^k) (h : mbit m = mbit n) : m = n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have := congrFun h i
  simp only [mbit] at this
  cases h1 : m.testBit i <;> cases h2 : n.testBit i <;> simp_all

theorem mbit_zero : mbit 0 = 0 := by funext i; simp [mbit]

section

variable {Γ M : Type} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M] {n a : ℕ} {f : ℕ → M}

/-- Wert der Marke auf Koordinaten. -/
def mkv (MK : List ℕ) (u : Vec) : ℕ := (comb (MK.map fun m => (m,0)) u.1 u.2).1

theorem val_mark (hM : Model M n a f) (μ : M →+ (ℕ → ZMod 2)) (MK : List ℕ) (hl : MK.length = n)
    (h : ∀ j < n, μ (f j) = mbit (MK.getD j 0)) (u : Vec) : μ (valM n f u) = mbit (mkv MK u) := by
  funext i
  let ψ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
  have h1 (x : Vec) : mbit x.1 i = ψ (row x i) := by
    have : ∀ a b : Bool, (if a then (1 : ZMod 2) else 0) = ψ (lift4 a b) := by decide
    exact this _ _
  have h2 : ∀ (x : ZMod 4) (y : ZMod 2), x.val • y = ψ x * y := by decide
  rw [mkv,h1,row_comb,lin,map_sum,valM,map_sum,Finset.sum_apply,List.length_map,hl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [map_nsmul,h j hj,Pi.smul_apply,h2,map_mul]
  congr 1
  have : (MK.map fun m => ((m,0) : Vec)).getD j (0,0) = (MK.getD j 0,0) := by simp [List.getD_eq_getElem?_getD,hl,hj]
  rw [this]; exact h1 (MK.getD j 0,0)

theorem nu_of_val (hM : Model M n a f) {u w : Vec} (h : valM n f u = valM n f w) (i : ℕ) (hi : i < n) :
    nu a i * row u i = nu a i * row w i := by
  have h0 := hM.inj u w h
  have h1 := h0 i (by omega)
  rw [tb_lo hi,tb_lo hi] at h1
  by_cases ha : i < a
  · have h2 := h0 (n+i) (by omega)
    rw [tb_hi,tb_hi] at h2
    simp only [row,h1,h2]
  · simp only [nu,ha,ite_false,row,h1]
    cases w.1.testBit i <;> cases u.2.testBit i <;> cases w.2.testBit i <;> decide

theorem val_of_nu (hM : Model M n a f) {u w : Vec} (h : ∀ i < n, nu a i * row u i = nu a i * row w i) : valM n f u = valM n f w :=
  val_nu hM.two h

theorem nu_trim (ha : a ≤ n) {u w : Vec} (h : trimV n a u = trimV n a w) (i : ℕ) (hi : i < n) : nu a i * row u i = nu a i * row w i := by
  have h1 := congrArg (fun v : Vec => v.1.testBit i) h
  have h2 := congrArg (fun v : Vec => v.2.testBit i) h
  simp only [trimV,Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and] at h1 h2
  by_cases h3 : i < a
  · simp only [h3,decide_true,Bool.true_and] at h2; simp only [row,h1,h2]
  · simp only [nu,h3,ite_false,row,h1]
    cases w.1.testBit i <;> cases u.2.testBit i <;> cases w.2.testBit i <;> decide

/-- Rechendaten einer Markenabbildung mit k Bits: Schnitt sec, Kernbasis ks (davon a' der Ordnung 4). -/
structure Sect where
  k : ℕ
  mb : List ℕ
  sec : List Vec
  ks : List Vec
  a : ℕ
  L : List Vec
  P : List Vec
  W : List Vec

def subOk (n a : ℕ) (D : Sect) : Bool :=
  let m := D.ks.length
  (Nat.beq D.mb.length n && (Nat.beq D.sec.length D.k && (Nat.beq D.L.length n && (Nat.beq D.P.length n && (Nat.beq D.W.length D.k && Nat.ble D.a m))))) &&
  (D.mb.all (fun x => Nat.blt x (2^D.k)) &&
  ((List.range n).all (fun j => Nat.blt j a || Sym.same (twice (D.L.getD j (0,0))) (0,0)) &&
  ((List.range m).all (fun i => let z := D.ks.getD i (0,0)
    Nat.beq (mkv D.mb z) 0 && (Sym.same (comb D.L z.1 z.2) (bif Nat.blt i D.a then (2^i,0) else (0,2^i)) &&
      (Nat.blt i D.a || Sym.same (trimV n a (twice z)) (0,0)))) &&
  ((List.range n).all (fun j => let p := D.P.getD j (0,0)
    Sym.same (trimV n a (plus (comb D.ks p.1 p.2) (comb D.sec (D.mb.getD j 0) 0))) (trimV n a (2^j,0))) &&
  (List.range D.k).all (fun i => let s := D.sec.getD i (0,0); let w := D.W.getD i (0,0)
    Sym.same (trimV n a (twice s)) (trimV n a (comb D.ks w.1 w.2)) && Nat.beq (mkv D.mb s) (2^i))))))

structure SubF (n a : ℕ) (D : Sect) : Prop where
  l1 : D.mb.length = n
  l2 : D.sec.length = D.k
  l3 : D.L.length = n
  l4 : D.P.length = n
  l5 : D.W.length = D.k
  le : D.a ≤ D.ks.length
  bd : ∀ x ∈ D.mb, x < 2^D.k
  ev : ∀ j < n, a ≤ j → twice (D.L.getD j (0,0)) = (0,0)
  ker : ∀ i < D.ks.length, mkv D.mb (D.ks.getD i (0,0)) = 0
  diag : ∀ i < D.ks.length, comb D.L (D.ks.getD i (0,0)).1 (D.ks.getD i (0,0)).2 = if i < D.a then (2^i,0) else (0,2^i)
  two : ∀ i < D.ks.length, D.a ≤ i → trimV n a (twice (D.ks.getD i (0,0))) = (0,0)
  one : ∀ j < n, trimV n a (plus (comb D.ks (D.P.getD j (0,0)).1 (D.P.getD j (0,0)).2) (comb D.sec (D.mb.getD j 0) 0)) = trimV n a (2^j,0)
  dbl : ∀ i < D.k, trimV n a (twice (D.sec.getD i (0,0))) = trimV n a (comb D.ks (D.W.getD i (0,0)).1 (D.W.getD i (0,0)).2)
  sec : ∀ i < D.k, mkv D.mb (D.sec.getD i (0,0)) = 2^i

theorem subF {D : Sect} (h : subOk n a D = true) : SubF n a D := by
  simp only [subOk,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at h
  obtain ⟨⟨a1,a2,a3,a4,a5,a6⟩,b1,b2,b3,b4,b5⟩ := h
  refine ⟨a1,a2,a3,a4,a5,a6,b1,fun j hj ha => ?_,fun i hi => (b3 i hi).1,fun i hi => ?_,fun i hi ha => ?_,fun j hj => Sym.same_eq (b4 j hj),
    fun i hi => Sym.same_eq (b5 i hi).1,fun i hi => (b5 i hi).2⟩
  · rcases b2 j hj with h | h
    · omega
    · exact Sym.same_eq h
  · rw [Sym.same_eq (b3 i hi).2.1]
    by_cases h : i < D.a
    · rw [if_pos h,Nat.blt_eq.mpr h]; rfl
    · have : Nat.blt i D.a = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact h
      rw [if_neg h,this]; rfl
  · rcases (b3 i hi).2.2 with h | h
    · omega
    · exact Sym.same_eq h

/-- Marke auf M mit Koordinatenbeschreibung. -/
structure Marked (M : Type) [AddCommGroup M] (n a : ℕ) (f : ℕ → M) (μ : M →+ (ℕ → ZMod 2)) (D : Sect) : Prop where
  model : Model M n a f
  ok : SubF n a D
  mark : ∀ j < n, μ (f j) = mbit (D.mb.getD j 0)

variable {μ : M →+ (ℕ → ZMod 2)} {D : Sect} (H : Marked M n a f μ D)
include H

theorem Marked.val (u : Vec) : μ (valM n f u) = mbit (mkv D.mb u) := val_mark H.model μ D.mb H.ok.l1 H.mark u

omit H in
theorem mkv_lt {k : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < 2^k) → ∀ u : Vec, mkv l u < 2^k
  | [],_,u => Nat.two_pow_pos k
  | x::l,h,u => by
    have ih := mkv_lt l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (u.1 >>> 1,u.2 >>> 1)
    have hx := h x List.mem_cons_self
    have h0 : (0 : ℕ) < 2^k := Nat.two_pow_pos k
    simp only [mkv,List.map_cons,comb] at ih ⊢
    cases u.1.testBit 0 <;> cases u.2.testBit 0 <;> simp only [cond_true,cond_false,plus]
    · exact ih
    · exact Nat.xor_lt_two_pow ih h0
    · exact Nat.xor_lt_two_pow ih hx
    · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ih hx) h0

theorem Marked.lt (u : Vec) : mkv D.mb u < 2^D.k := mkv_lt _ H.ok.bd u

/-- Koordinaten auf dem Kern. -/
theorem Marked.coord (c : Vec) (i : ℕ) (hi : i < D.ks.length) :
    row (comb D.L (comb D.ks c.1 c.2).1 (comb D.ks c.1 c.2).2) i = nu D.a i * row c i := by
  rw [row_comb]
  change lin D.L (row (comb D.ks c.1 c.2)) i = _
  rw [row_comb]
  change lin D.L (lin D.ks (row c)) i = _
  rw [lin_lin]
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
  rw [Finset.sum_eq_single i]
  · rw [H.ok.diag i hi,h3,if_pos rfl,mul_comm]
  · intro j hj hji
    rw [H.ok.diag j (Finset.mem_range.mp hj),h3,if_neg (Ne.symm hji),mul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr hi) hn

/-- Die Koordinaten hängen nur vom Wert ab. -/
theorem Marked.fact {u w : Vec} (h : valM n f u = valM n f w) (i : ℕ) : row (comb D.L u.1 u.2) i = row (comb D.L w.1 w.2) i := by
  rw [row_comb,row_comb]
  change lin D.L (row u) i = lin D.L (row w) i
  rw [lin,lin,H.ok.l3]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have h1 := nu_of_val H.model h j hj
  by_cases ha : j < a
  · simp only [nu,ha,ite_true,one_mul] at h1; rw [h1]
  · have h2 := congrFun (row_twice (D.L.getD j (0,0))) i
    rw [H.ok.ev j hj (not_lt.mp ha),row_zero,Pi.zero_apply] at h2
    simp only [nu,ha,ite_false] at h1
    have key : ∀ x y l : ZMod 4, 2*x = 2*y → 0 = l + l → x*l = y*l := by decide
    exact key _ _ _ h1 h2

/-- Kernelemente sind Kombinationen der Kernbasis. -/
theorem Marked.span (x : M) (hx : μ x = 0) : ∃ c : Vec, x = valM n f (comb D.ks c.1 c.2) := by
  have F := H.ok
  have four := H.model.four
  obtain ⟨u,rfl⟩ := H.model.surj x
  let MK : List Vec := D.mb.map fun m => (m,0)
  have hl : MK.length = n := by rw [List.length_map,F.l1]
  have hm : (comb MK u.1 u.2).1 = 0 := by
    have := H.val u; rw [hx,← mbit_zero] at this
    exact (mbit_inj (Nat.two_pow_pos _) (H.lt u) this).symm
  have hmk (j : ℕ) (hj : j < n) : MK.getD j (0,0) = (D.mb.getD j 0,0) := by simp [MK,List.getD_eq_getElem?_getD,F.l1,hj]
  have e1 : valM n f u = valM n f (comb D.ks (comb D.P u.1 u.2).1 (comb D.P u.1 u.2).2) +
      valM n f (comb D.sec (comb MK u.1 u.2).1 (comb MK u.1 u.2).2) := by
    have a1 (T S : List Vec) (hS : S.length = n) : valM n f (comb T (comb S u.1 u.2).1 (comb S u.1 u.2).2) =
        ∑ j ∈ Finset.range n, (row u j).val • valM n f (comb T (S.getD j (0,0)).1 (S.getD j (0,0)).2) := by
      -- linear in den Zeilen
      let θ : Vec → M := fun v => valM n f (comb T v.1 v.2)
      let G : ℕ → M := fun i => valM n f (T.getD i (0,0))
      have hθ (v : Vec) : θ v = valM T.length G v := comb_sum four T v.1 v.2
      change θ _ = ∑ j ∈ Finset.range n, (row u j).val • θ _
      rw [hθ,comb_sum four S u.1 u.2,hS]
      exact Finset.sum_congr rfl fun j _ => by rw [hθ]
    rw [a1 _ _ F.l4,a1 _ _ hl,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [← nsmul_add,← valM_plus four,hmk j hj,val_of_nu H.model (nu_trim H.model.le (F.one j hj)),valM_unit hj]
  have e2 : valM n f (comb D.sec 0 (comb MK u.1 u.2).2) = valM n f (comb D.ks (comb D.W (comb MK u.1 u.2).2 0).1 (comb D.W (comb MK u.1 u.2).2 0).2) := by
    generalize (comb MK u.1 u.2).2 = h
    let G : ℕ → M := fun i => valM n f (D.ks.getD i (0,0))
    have hθ (v : Vec) : valM n f (comb D.ks v.1 v.2) = valM D.ks.length G v := comb_sum four D.ks v.1 v.2
    rw [hθ,comb_sum four D.sec,comb_sum four D.W,F.l2,F.l5]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hθ,← val_of_nu H.model (nu_trim H.model.le (F.dbl i (Finset.mem_range.mp hi)))]
    change _ = _ • valM n f (0,(D.sec.getD i (0,0)).1)
    rw [valM_twice four]
    simp only [row,Nat.zero_testBit]
    cases h.testBit i
    · change 0 • _ = 0 • _; rw [zero_nsmul,zero_nsmul]
    · change 2 • _ = 1 • _; rw [two_nsmul,one_nsmul]
  rw [hm,e2] at e1
  refine ⟨plus (comb D.P u.1 u.2) (comb D.W (comb MK u.1 u.2).2 0),e1.trans ?_⟩
  let G : ℕ → M := fun i => valM n f (D.ks.getD i (0,0))
  have hθ (v : Vec) : valM n f (comb D.ks v.1 v.2) = valM D.ks.length G v := comb_sum four D.ks v.1 v.2
  rw [hθ,hθ,hθ,← valM_plus four]

theorem Marked.ks_ker (i : ℕ) : μ (valM n f (D.ks.getD i (0,0))) = 0 := by
  by_cases hi : i < D.ks.length
  · rw [H.val,H.ok.ker i hi,mbit_zero]
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (not_lt.mp hi)]
    change μ (valM n f (0,0)) = 0
    rw [valM_zero,map_zero]

/-- Basis des Kerns. -/
def Marked.kap (i : ℕ) : μ.ker := ⟨valM n f (D.ks.getD i (0,0)),H.ks_ker i⟩

theorem Marked.kap_val (c : Vec) : (valM D.ks.length H.kap c).1 = valM n f (comb D.ks c.1 c.2) := by
  rw [comb_sum H.model.four,valM]
  change μ.ker.subtype _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_nsmul μ.ker.subtype _ _

theorem Marked.sub_model : Model μ.ker D.ks.length D.a H.kap := by
  have F := H.ok
  refine ⟨fun x => Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact H.model.four _),F.le,fun j hj ha => Subtype.ext ?_,fun u w h => ?_,fun x => ?_⟩
  · change valM n f _ + valM n f _ = 0
    rw [← valM_twice H.model.four,← valM_zero (n := n) (f := f)]
    refine val_of_nu H.model (nu_trim H.model.le ?_)
    rw [show ((0,(D.ks.getD j (0,0)).1) : Vec) = twice (D.ks.getD j (0,0)) from rfl,F.two j hj ha]; simp [trimV]
  · have h1 : valM n f (comb D.ks u.1 u.2) = valM n f (comb D.ks w.1 w.2) := by rw [← H.kap_val,← H.kap_val,h]
    have h10 (i : ℕ) (hi : i < D.ks.length) : nu D.a i * row u i = nu D.a i * row w i := by
      rw [← H.coord u i hi,← H.coord w i hi]; exact H.fact h1 i
    intro K hK
    by_cases hn : K < D.ks.length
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
  · obtain ⟨c,hc⟩ := H.span x.1 x.2
    exact ⟨c,Subtype.ext (by rw [H.kap_val,← hc])⟩

omit H in
/-- Entwichten. -/
def unsc (n a : ℕ) (u : Vec) : Vec := ((u.1 % 2^a) ||| (((u.2 % 2^n) >>> a) <<< a),u.2 % 2^a)

omit H in
theorem unsc_fine {n a : ℕ} (h : a ≤ n) (u : Vec) : Fine n a (unsc n a u) := by
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi => ?_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  simp only [unsc,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have h1 : ¬ i < a := by omega
  have h2 : a ≤ i := by omega
  have h3 : ¬ a + (i-a) < n := by omega
  simp [h1,h3]

omit H in
theorem unsc_row {n a : ℕ} {u : Vec} {x : ZMod 4} {i : ℕ} (hi : i < n) (h : row u i = nu a i * x) : nu a i * row (unsc n a u) i = row u i := by
  simp only [row,unsc,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] at h ⊢
  by_cases h1 : i < a
  · simp [h1,not_le.mpr h1,nu]
  · have h2 := not_lt.mp h1
    have h3 : a + (i-a) = i := by omega
    simp only [nu,h1,ite_false] at h
    simp only [nu,h1,h2,h3,hi,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_or,ite_false]
    revert h; revert x
    cases u.1.testBit i <;> cases u.2.testBit i <;> decide

/-- Koordinaten eines Kernelements, berechnet. -/
theorem Marked.calc (u : Vec) (hu : μ (valM n f u) = 0) :
    (valM D.ks.length H.kap (unsc D.ks.length D.a (comb D.L u.1 u.2))).1 = valM n f u := by
  obtain ⟨c,hc⟩ := H.span _ hu
  rw [hc,← H.kap_val]
  refine congrArg Subtype.val ?_
  refine val_of_nu H.sub_model fun i hi => ?_
  have h1 := (H.fact hc i).trans (H.coord c i hi)
  rw [unsc_row hi h1,h1]

/-! ### Rechnen mit Marken -/

omit H in
/-- g erhält den Kern der Marke. -/
def Keeps (μ : M →+ (ℕ → ZMod 2)) (g : Γ) : Prop := ∀ x, μ x = 0 ↔ μ (g • x) = 0

omit H in
theorem Keeps.eq {g : Γ} (h : Keeps μ g) (x y : M) : μ x = μ y ↔ μ (g•x) = μ (g•y) := by
  rw [← sub_eq_zero,← map_sub,h (x-y),smul_sub,map_sub,sub_eq_zero]

omit H in
def lab (μ : M →+ (ℕ → ZMod 2)) (m : ℕ) : Set M := {x | μ x = mbit m}

omit H in
def secv (D : Sect) (m : ℕ) : Vec := comb D.sec m 0

theorem Marked.sec_mk (m : ℕ) (hm : m < 2^D.k) : mkv D.mb (secv D m) = m := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have h1 : mbit (mkv D.mb (secv D m)) = ∑ j ∈ Finset.range D.k, (row (m,0) j).val • mbit (2^j) := by
    rw [← H.val,secv,comb_sum H.model.four,map_sum,H.ok.l2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_nsmul,H.val,H.ok.sec j (Finset.mem_range.mp hj)]
  have h2 := congrFun h1 i
  rw [Finset.sum_apply] at h2
  have h3 (j : ℕ) : ((row (m,0) j).val • mbit (2^j)) i = if j = i then mbit m i else 0 := by
    simp only [Pi.smul_apply,mbit,row,Nat.zero_testBit]
    by_cases hj : j = i
    · subst hj; simp only [Nat.testBit_two_pow_self,ite_true]
      cases m.testBit j <;> decide
    · simp [hj,Nat.testBit_two_pow_of_ne hj]
  simp only [h3,Finset.sum_ite_eq',Finset.mem_range] at h2
  by_cases hi : i < D.k
  · simp only [hi,ite_true,mbit] at h2
    cases h4 : (mkv D.mb (secv D m)).testBit i <;> cases h5 : m.testBit i <;> simp_all
  · have hp := Nat.pow_le_pow_right two_pos (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow ((H.lt _).trans_le hp),Nat.testBit_lt_two_pow (hm.trans_le hp)]

open scoped Pointwise in
theorem Marked.lab_act {T : List Vec} {g : Γ} (h : Acts n f T g) (hk : Keeps μ g) (m : ℕ) (hm : m < 2^D.k) :
    g • lab μ m = lab μ (mkv D.mb (comb T (secv D m).1 (secv D m).2)) := by
  have h0 : μ (valM n f (secv D m)) = mbit m := by rw [H.val,H.sec_mk m hm]
  have h1 : μ (g • valM n f (secv D m)) = mbit (mkv D.mb (comb T (secv D m).1 (secv D m).2)) := by
    rw [← h.comb H.model,H.val]
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change μ (g⁻¹•x) = mbit m ↔ μ x = _
  rw [← h0,← h1,hk.eq,smul_inv_smul]

open scoped Pointwise in
/-- Der Rechenbereich: Matrizen und Marken. -/
def Marked.calcs : Calc (List Vec) Γ (Set M) where
  mul := fun T S => (Descent.comp (T,(0,0)) (S,(0,0))).1
  act := fun T m => mkv D.mb (comb T (secv D m).1 (secv D m).2)
  rep := fun T g => Acts n f T g ∧ Keeps μ g
  lab := lab μ
  dom := fun m => m < 2^D.k
  inj := fun m m' h h' he => by
    have h0 : valM n f (secv D m) ∈ lab μ m := by change μ _ = _; rw [H.val,H.sec_mk m h]
    rw [he] at h0
    change μ _ = _ at h0
    rw [H.val,H.sec_mk m h] at h0
    exact mbit_inj h h' h0
  rep_mul := by
    rintro T S g g' ⟨h1,h2⟩ ⟨h3,h4⟩
    refine ⟨⟨by rw [Descent.comp,List.length_map,h3.1],fun j hj => ?_⟩,fun x => by rw [h4 x,h2 _,mul_smul]⟩
    have hj' : j < S.length := h3.1 ▸ hj
    rw [mul_smul,h3.2 j hj,← h1.comb H.model]
    simp [Descent.comp,List.getD_eq_getElem?_getD,hj']
  rep_act := by
    rintro T g ⟨h1,h2⟩ m hm
    exact ⟨H.lt _,H.lab_act h1 h2 m hm⟩

/-! ### Fasern -/

omit H in
def elt (D : Sect) (y : Vec) (T : List Vec) : Elt :=
  (D.ks.map fun z => let w := comb T z.1 z.2; unsc D.ks.length D.a (comb D.L w.1 w.2),
    let w := plus (comb T y.1 y.2) (minus y); unsc D.ks.length D.a (comb D.L w.1 w.2))

/-- g wirkt auf der Faser affin. -/
theorem Marked.aff {T : List Vec} {g : Γ} (h : Acts n f T g) (hk : Keeps μ g) (y : Vec) (hy : μ (g • valM n f y) = μ (valM n f y)) :
    Aff D.ks.length H.kap (fun x : μ.ker => valM n f y + x.1) (elt D y T) g := by
  have h0 : μ (valM n f (plus (comb T y.1 y.2) (minus y))) = 0 := by
    rw [valM_plus H.model.four,valM_minus H.model.four,h.comb H.model,map_add,map_neg,hy,add_neg_cancel]
  let θ : μ.ker →+ μ.ker := {
    toFun := fun x => ⟨g•x.1,(hk _).mp x.2⟩
    map_zero' := Subtype.ext (smul_zero _)
    map_add' := fun x y => Subtype.ext (smul_add _ _ _) }
  refine ⟨θ,by simp [elt],fun j hj => ?_,fun x => ?_⟩
  · refine Subtype.ext ?_
    have h1 : μ (g • valM n f (D.ks.getD j (0,0))) = 0 := (hk _).mp (H.ks_ker j)
    rw [← h.comb H.model] at h1
    have h2 := H.calc _ h1
    have h3 : (elt D y T).1.getD j (0,0) = unsc D.ks.length D.a (comb D.L (comb T (D.ks.getD j (0,0)).1 (D.ks.getD j (0,0)).2).1
        (comb T (D.ks.getD j (0,0)).1 (D.ks.getD j (0,0)).2).2) := by
      simp [elt,List.getD_eq_getElem?_getD,hj]
    rw [h3,h2,h.comb H.model]; rfl
  · have h2 := H.calc _ h0
    change g • (valM n f y + x.1) = valM n f y + (g • x.1 + (valM D.ks.length H.kap (elt D y T).2).1)
    have h3 : (valM D.ks.length H.kap (elt D y T).2).1 = valM n f (plus (comb T y.1 y.2) (minus y)) := h2
    rw [h3,valM_plus H.model.four,valM_minus H.model.four,h.comb H.model,smul_add]
    abel

omit H in
/-- Eine Marke: y, Lauf, Schlüssel des Zustands, Bahnenzahl. -/
def spot (chain : List (List Vec × ℕ)) (D : Sect) (y : ℕ) (cs : List (Option (List ℕ))) (key : List ℕ) (O : List ℕ) : Bool :=
  match run (fun T S => (Descent.comp (T,(0,0)) (S,(0,0))).1) (fun T m => mkv D.mb (comb T (secv D m).1 (secv D m).2)) y chain cs with
  | none => false
  | some (O',s) => Nat.blt y (2^D.k) && (State.same O' O && (s.all (fun x => Nat.beq x.2 2 || still D.ks.length (elt D (secv D y) x.1)) &&
      State.same ((trim D.ks.length (s.map fun x => elt D (secv D y) x.1)).map (enc D.ks.length (D.ks.length+D.a))) key))

theorem same_iff_eq {x y : List ℕ} (h : State.same x y = true) : x = y := State.same_eq h

open scoped Pointwise

theorem Marked.fiber_eq (y : ℕ) (hy : y < 2^D.k) : Set.range (fun x : μ.ker => valM n f (secv D y) + x.1) = lab μ y := by
  have h0 : μ (valM n f (secv D y)) = mbit y := by rw [H.val,H.sec_mk y hy]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change μ (_ + z.1) = _
    rw [map_add,h0,show μ z.1 = 0 from z.2,add_zero]
  · intro hx
    exact ⟨⟨x - valM n f (secv D y),by change μ _ = 0; rw [map_sub,h0,show μ x = mbit y from hx,sub_self]⟩,add_sub_cancel _ _⟩

theorem Marked.spot_cnt {es : List (List Vec × ℕ)} {gs : List (Γ × ℕ)} (hr : Reps H.calcs es gs) (hp : Prim gs) {y c : ℕ}
    {cs : List (Option (List ℕ))} {key O : List ℕ} (h : spot es D y cs key O = true)
    (hc : St D.ks.length D.a (key.map (dec D.ks.length (D.ks.length+D.a))) c) :
    (∀ m ∈ O, m < 2^D.k) ∧ (∀ z : Set M, (∃ m ∈ O, lab μ m = z) ↔ ∃ g ∈ cl (gs.map Prod.fst), g • lab μ y = z) ∧
      Cnt (stab (cl (gs.map Prod.fst)) (lab μ y)) (lab μ y) c := by
  unfold spot at h
  split at h
  · cases h
  rename_i O' s hq
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  obtain ⟨hy,h1,h2,h3⟩ := h
  obtain rfl := State.same_eq h1
  obtain ⟨ts,t1,t2,t3,t4,t5⟩ := run_sound H.calcs y hy es gs cs O' s hr hp hq
  refine ⟨t4,t5,?_⟩
  have h0 : μ (valM n f (secv D y)) = mbit y := by rw [H.val,H.sec_mk y hy]
  have hts (g : Γ) (hg : g ∈ ts.map Prod.fst) : g • lab μ y = lab μ y := by
    have : g ∈ stab (cl (gs.map Prod.fst)) (lab μ y) := t3 ▸ Subgroup.subset_closure hg
    exact this.2
  have hfine : ∀ e ∈ trim D.ks.length (s.map fun x => elt D (secv D y) x.1),
      dec D.ks.length (D.ks.length+D.a) (enc D.ks.length (D.ks.length+D.a) e) = e := by
    intro e he
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    refine dec_enc (by simp [elt]) ?_ (unsc_fine H.ok.le _)
    intro r hr
    obtain ⟨z,-,rfl⟩ := List.mem_map.mp hr
    exact unsc_fine H.ok.le _
  have hkey : key.map (dec D.ks.length (D.ks.length+D.a)) = trim D.ks.length (s.map fun x => elt D (secv D y) x.1) := by
    rw [← State.same_eq h3,List.map_map]
    conv_rhs => rw [← List.map_id (trim _ _)]
    exact List.map_congr_left fun e he => hfine e he
  rw [hkey] at hc
  have hA : List.Forall₂ (Aff D.ks.length H.kap (fun x : μ.ker => valM n f (secv D y) + x.1)) (s.map fun x => elt D (secv D y) x.1)
      (ts.map Prod.fst) := by
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    have key : ∀ (s : List (List Vec × ℕ)) (ts : List (Γ × ℕ)), Reps H.calcs s ts → (∀ g ∈ ts.map Prod.fst, g • lab μ y = lab μ y) →
        List.Forall₂ (fun x t => Aff D.ks.length H.kap (fun x : μ.ker => valM n f (secv D y) + x.1) (elt D (secv D y) x.1) t.1) s ts := by
      intro s ts hr
      induction hr with
      | nil => exact fun _ => .nil
      | @cons a b l l' h _ ih =>
        intro hs
        refine .cons (H.aff h.1.1 h.1.2 _ ?_) (ih fun g hg => hs g (List.mem_cons_of_mem _ hg))
        have h5 := hs b.1 List.mem_cons_self
        have h6 : b.1 • valM n f (secv D y) ∈ lab μ y := by
          rw [← h5]; exact Set.smul_mem_smul_set h0
        exact (show μ _ = mbit y from h6).trans h0.symm
    exact key s ts t1 hts
  have h2' : List.Forall₂ (fun e t => t.2 = 2 ∨ still D.ks.length e = true) (s.map fun x => elt D (secv D y) x.1) ts := by
    rw [List.forall₂_map_left_iff]
    have key : ∀ (s : List (List Vec × ℕ)) (ts : List (Γ × ℕ)), Reps H.calcs s ts → (∀ x ∈ s, x.2 = 2 ∨ still D.ks.length (elt D (secv D y) x.1) = true) →
        List.Forall₂ (fun (x : List Vec × ℕ) (t : Γ × ℕ) => t.2 = 2 ∨ still D.ks.length (elt D (secv D y) x.1) = true) s ts := by
      intro s ts hr
      induction hr with
      | nil => exact fun _ => .nil
      | @cons a b l l' h _ ih =>
        intro hs
        refine .cons ?_ (ih fun x hx => hs x (List.mem_cons_of_mem _ hx))
        rw [← h.2]; exact hs a List.mem_cons_self
    exact key s ts t1 h2
  have := hc.mixed H.sub_model (q := fun x : μ.ker => valM n f (secv D y) + x.1) (fun x x' h => Subtype.ext (add_left_cancel h)) ts hA t2 h2' (fun g hg => by
      rw [H.fiber_eq y hy,mem_fixS]
      intro x
      have h5 := hts g hg
      constructor
      · intro hx; rw [← h5]; exact Set.smul_mem_smul_set hx
      · intro hx; rw [← h5] at hx; exact (Set.smul_mem_smul_set_iff).mp hx)
  rwa [H.fiber_eq y hy,t3] at this

/-! ### Alle Marken -/

omit H in
theorem Cnt.fiber' {X Y : Type} [MulAction Γ X] [MulAction Γ Y] {G : Subgroup Γ} (π : X → Y) (hπ : ∀ g ∈ G, ∀ x, π (g•x) = g•π x) (y : Y) {n : ℕ}
    (h : Cnt (stab G y) {x | π x = y} n) : Cnt G {x | ∃ g ∈ G, g•y = π x} n := by
  refine Cnt.shrink (S₁ := {x | π x = y}) h (fun x hx => ⟨1,one_mem _,by rw [one_smul]; exact hx.symm⟩) ?_ ?_
  · intro g hg x hx hgx
    have h1 : π x = y := hx
    have h2 : π (g•x) = y := hgx
    rw [hπ g hg,h1] at h2; exact h2
  · rintro x ⟨g,hg,he⟩
    refine ⟨g⁻¹•x,?_,g,hg,smul_inv_smul g x⟩
    change π (g⁻¹•x) = y
    rw [hπ _ (inv_mem hg),← he,inv_smul_smul]

omit H in
theorem Cnt.fibers' {X Y : Type} [MulAction Γ X] [MulAction Γ Y] {G : Subgroup Γ} (π : X → Y) (hπ : ∀ g ∈ G, ∀ x, π (g•x) = g•π x) :
    ∀ (l : List (Y × ℕ)), l.Pairwise (fun p q => ∀ g ∈ G, g•p.1 ≠ q.1) →
      (∀ p ∈ l, Cnt (stab G p.1) {x | π x = p.1} p.2) →
      Cnt G {x | ∃ p ∈ l, ∃ g ∈ G, g•p.1 = π x} (l.map Prod.snd).sum
  | [],_,_ => ⟨[],rfl,fun _ h => absurd h List.not_mem_nil,.nil,fun _ ⟨_,h,_⟩ => absurd h List.not_mem_nil⟩
  | p::l,hp,hc => by
    rw [List.pairwise_cons] at hp
    rw [List.map_cons,List.sum_cons]
    refine ((hc p List.mem_cons_self).fiber' π hπ p.1).union
      (Cnt.fibers' π hπ l hp.2 fun q hq => hc q (List.mem_cons_of_mem _ hq)) (fun x => ?_) ?_ ?_
    · constructor
      · rintro ⟨q,hq,h⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inl h
        · exact .inr ⟨q,hq,h⟩
      · rintro (h | ⟨q,hq,h⟩)
        · exact ⟨p,List.mem_cons_self,h⟩
        · exact ⟨q,List.mem_cons_of_mem _ hq,h⟩
    · rintro x ⟨g,hg,h1⟩ ⟨q,hq,k,hk,h2⟩
      refine hp.1 q hq (k⁻¹*g) (mul_mem (inv_mem hk) hg) ?_
      rw [mul_smul,h1,← h2,inv_smul_smul]
    · rintro g hg x ⟨k,hk,h⟩
      exact ⟨g*k,mul_mem hg hk,by rw [mul_smul,h,hπ g hg]⟩

omit H in
/-- Liste (y,O,c): Bahnen getrennt, jede gute Marke kommt vor, keine schlechte. -/
def coverOk (k : ℕ) (good : ℕ → Bool) (l : List (ℕ × List ℕ × ℕ)) : Bool :=
  apart l && (l.all (fun p => p.2.1.all good) && (List.range (2^k)).all fun m => !good m || l.any fun p => has p.2.1 m)
where
  apart : List (ℕ × List ℕ × ℕ) → Bool
    | [] => true
    | p::l => l.all (fun q => !has p.2.1 q.1) && apart l

theorem Marked.count {es : List (List Vec × ℕ)} {gs : List (Γ × ℕ)} (hr : Reps H.calcs es gs)
    (good : ℕ → Bool) (l : List (ℕ × List ℕ × ℕ)) (h : coverOk D.k good l = true)
    (hl : ∀ p ∈ l, p.1 < 2^D.k ∧ (∀ m ∈ p.2.1, m < 2^D.k) ∧ (∀ z : Set M, (∃ m ∈ p.2.1, lab μ m = z) ↔ ∃ g ∈ cl (gs.map Prod.fst), g • lab μ p.1 = z) ∧
      Cnt (stab (cl (gs.map Prod.fst)) (lab μ p.1)) (lab μ p.1) p.2.2) :
    Cnt (cl (gs.map Prod.fst)) {x | ∃ m < 2^D.k, good m = true ∧ μ x = mbit m} (l.map fun p => p.2.2).sum := by
  set G := cl (gs.map Prod.fst) with hG
  simp only [coverOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true] at h
  obtain ⟨h1,h2,h3⟩ := h
  have hk : ∀ g ∈ G, Keeps μ g := by
    have h0 : ∀ g ∈ gs.map Prod.fst, Keeps μ g := by
      clear hl h1 h2 h3 hG
      induction hr with
      | nil => exact fun _ h => absurd h List.not_mem_nil
      | cons h _ ih =>
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact h.1.2
        · exact ih g hg
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ => Keeps μ g) (fun g hg => h0 g hg) (fun x => by rw [one_smul]) ?_ ?_ hg
    · intro a b _ _ ha hb x; rw [hb x,ha _,mul_smul]
    · intro a _ ha x; rw [ha (a⁻¹•x),smul_inv_smul]
  let π : M → Set M := fun x => {z | μ z = μ x}
  have hπ : ∀ g ∈ G, ∀ x, π (g•x) = g • π x := by
    intro g hg x
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change μ z = μ (g•x) ↔ μ (g⁻¹•z) = μ x
    rw [(hk g hg).eq (g⁻¹•z) x,smul_inv_smul]
  have lab_mem (m : ℕ) (hm : m < 2^D.k) : valM n f (secv D m) ∈ lab μ m := by
    change μ _ = _; rw [H.val,H.sec_mk m hm]
  have hπl (x : M) (m : ℕ) (hm : m < 2^D.k) : π x = lab μ m ↔ μ x = mbit m := by
    constructor
    · intro h; have : x ∈ π x := rfl
      rw [h] at this; exact this
    · intro h; ext z; change μ z = μ x ↔ μ z = mbit m; rw [h]
  have inj (m m' : ℕ) (hm : m < 2^D.k) (hm' : m' < 2^D.k) (h : lab μ m = lab μ m') : m = m' := by
    have h0 := lab_mem m hm
    rw [h] at h0
    have h0 : μ _ = mbit m' := h0
    rw [H.val,H.sec_mk m hm] at h0
    exact mbit_inj hm hm' h0
  have key := Cnt.fibers' (G := G) π hπ (l.map fun p => (lab μ p.1,p.2.2)) (by
    rw [List.pairwise_map]
    clear h2 h3
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      simp only [coverOk.apart,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h1
      refine List.pairwise_cons.mpr ⟨fun q hq g hg he => ?_,ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h1.2⟩
      obtain ⟨m,hm,h4⟩ := ((hl p List.mem_cons_self).2.2.1 _).mpr ⟨g,hg,he⟩
      have h5 := inj m q.1 ((hl p List.mem_cons_self).2.1 m hm) (hl q (List.mem_cons_of_mem _ hq)).1 h4
      have h6 := h1.1 q hq
      rw [← Bool.not_eq_true,has_iff] at h6
      exact h6 (h5 ▸ hm)) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have : {x | π x = lab μ q.1} = lab μ q.1 := by ext x; exact hπl x q.1 (hl q hq).1
    rw [this]; exact (hl q hq).2.2.2)
  rw [List.map_map] at key
  refine Eq.mp (congrArg (fun S => Cnt G S _) ?_) key
  symm
  ext x
  constructor
  · rintro ⟨m,hm,h4,h5⟩
    rcases h3 m hm with h | ⟨p,hp,h⟩
    · rw [h4] at h; cases h
    · obtain ⟨g,hg,h6⟩ := ((hl p hp).2.2.1 _).mp ⟨m,has_iff.mp h,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,g,hg,h6.trans ((hπl x m hm).mpr h5).symm⟩
  · rintro ⟨_,hp,g,hg,h4⟩
    obtain ⟨p,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨m,hm,h5⟩ := ((hl p hq).2.2.1 _).mpr ⟨g,hg,h4⟩
    exact ⟨m,(hl p hq).2.1 m hm,h2 p hq m hm,(hπl x m ((hl p hq).2.1 m hm)).mp h5.symm⟩

end

end Gruppen2048.Fifth.State
