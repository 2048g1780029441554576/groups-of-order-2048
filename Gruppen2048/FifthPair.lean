module

public import Gruppen2048.FifthAsk

/-! Ein Paar (Q, φ): Zahl der zulässigen Klassen bis auf Fahnenpaare aus reinen Rechenprüfungen. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State
open scoped Pointwise

variable {Q A : Type} [Group Q] [AddCommGroup A] {E : Md A} {O : Op A} {N : Act} {φ : Q →* AddAut A} {rs : Code} {xs : List Q}
  {gs : List ℕ} {J m : ℕ} {UP UB : List UC} {D : Dat} {μ ν : A →+ ZMod 2}

def psi : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _

/-! ### Tabellen -/

def tab1 (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0
def tab3 : List (ℕ × ℕ) → ℕ → ℕ
  | [],_ => 0
  | (a,b)::l,i => bif Nat.beq a i then b else tab3 l i
def tab2 (l : List (ℕ × ℕ)) (p q : ℕ) : ℕ := tab3 l (4*p+q)

/-! ### Marken als additive Abbildung -/

theorem model_hom {M : Type} [AddCommGroup M] {n a : ℕ} {f : ℕ → M} (hM : Model M n a f) (g : ℕ → ℕ → ZMod 2) :
    ∃ μ : M →+ (ℕ → ZMod 2), ∀ j < n, μ (f j) = g j := by
  choose s hs using hM.surj
  have h2 : ∀ x y : ZMod 4, 2*x = 2*y → psi x = psi y := by decide
  have hu {u w : Vec} (h : valM n f u = valM n f w) (j : ℕ) (hj : j < n) : psi (row u j) = psi (row w j) := by
    have h1 := nu_of_val hM h j hj
    by_cases ha : j < a
    · simp only [nu,ha,ite_true,one_mul] at h1; rw [h1]
    · simp only [nu,ha,ite_false] at h1; exact h2 _ _ h1
  refine ⟨AddMonoidHom.mk' (fun x => ∑ j ∈ Finset.range n, psi (row (s x) j) • g j) fun x y => ?_,fun j hj => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : valM n f (s (x+y)) = valM n f (plus (s x) (s y)) := by rw [hs,valM_plus hM.four,hs,hs]
    rw [hu this j (Finset.mem_range.mp hj),row_plus,Pi.add_apply,map_add,add_smul]
  · change ∑ i ∈ Finset.range n, psi (row (s (f j)) i) • g i = g j
    have h1 : valM n f (s (f j)) = valM n f (2^j,0) := by rw [hs,valM_unit hj]
    rw [Finset.sum_eq_single j]
    · rw [hu h1 j hj,row_unit,if_pos rfl,map_one,one_smul]
    · intro i hi hij
      rw [hu h1 i (Finset.mem_range.mp hi),row_unit,if_neg hij,map_zero,zero_smul]
    · intro hn; exact absurd (Finset.mem_range.mpr hj) hn

theorem mkv_bit : ∀ (L : List ℕ) (u : Vec) (i : ℕ), mbit (mkv L u) i = ∑ j ∈ Finset.range L.length, psi (row u j) * mbit (L.getD j 0) i := by
  intro L u i
  have h1 (x : Vec) : mbit x.1 i = psi (row x i) := by
    have : ∀ a b : Bool, (if a then (1 : ZMod 2) else 0) = psi (lift4 a b) := by decide
    exact this _ _
  rw [mkv,h1,row_comb,lin,map_sum,List.length_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [map_mul]
  have : (L.map fun m => ((m,0) : Vec)).getD j (0,0) = (L.getD j 0,0) := by simp [List.getD_eq_getElem?_getD,hj]
  rw [this,← h1]

theorem psi_b2 (m l : ℕ) : psi (row (m,0) l) = mbit m l := by
  have : ∀ a : Bool, psi (lift4 a false) = if a then (1 : ZMod 2) else 0 := by decide
  simp only [row,Nat.zero_testBit,mbit]; exact this _

/-- Hintereinanderausführung linearer Marken. -/
theorem mkv_comp (R mb : List ℕ) (u : Vec) (i : ℕ) :
    mbit (mkv R (mkv mb u,0)) i = ∑ j ∈ Finset.range mb.length, psi (row u j) * mbit (mkv R (mb.getD j 0,0)) i := by
  simp only [mkv_bit R,psi_b2,mkv_bit mb,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-! ### Fragen einmal je Kern -/

structure Base2 (rs : Code) (gs : List ℕ) (J c : ℕ) (us : List ℕ) (L e : ℕ) (UA : List UC) : Prop where
  low : ∀ u ∈ c::us, u < rs.length
  same : (asks rs gs c (c::us)).all (fun p => Same p.2) = true
  flat : (List.range (rs.length+1)).all (fun q => !(ask rs gs c c q).1) = true
  len : (asks rs gs c (c::us)).length = L
  ua : ucols J ((asks rs gs c (c::us)).map fun p => diff p.2) = UA
  ex : bits ((asks rs gs c (c::us)).map Prod.fst) = e

/-- Koordinate, an der μ bzw. ν abgelesen wird. -/
def Reads (E : Md A) (μ : A →+ ZMod 2) (p : ℕ) : Prop := p < 3 ∧ ∀ x, μ (E.pr x) = psi (x p)

/-- Markenzeilen passen zu den Rohbits. -/
def rawOk (N : Act) (J L w pm pn : ℕ) (UA : List UC) (zs : List Vec) (mb RM RV : List ℕ) : Bool :=
  let ua := acols N L UA
  (List.range zs.length).all fun j => let z := zs.getD j (0,0); let r := (comb ua z.1 z.2).1; let b := mb.getD j 0
    Nat.beq ((r >>> (L*pm)) % 2^L) (mkv RM (b,0) % 2^L) && Nat.beq ((r >>> (L*pn)) % 2^w) (mkv RV (b,0) % 2^w)

def good (w L e : ℕ) (RM RV : List ℕ) (b : ℕ) : Bool := goodRaw w L e (mkv RM (b,0)) (mkv RV (b,0))

theorem adm_mark (S : Sp E O N φ rs xs gs J m UP UB D) (T : Tri φ μ ν) {c L e pm pn : ℕ} {us : List ℕ} {UA : List UC}
    (H : Base2 rs gs J c us L e UA)
    (B : Base Q (PC.word xs (2^c)) {x | ∃ u ∈ c::us, x = PC.word xs (2^u)} {x | x ∈ xs})
    (hpm : Reads E μ pm) (hpn : Reads E ν pn) {mb RM RV : List ℕ} (hl : mb.length = D.zs.length)
    (h : rawOk N J L (rs.length+1) pm pn UA D.zs mb RM RV = true) {f : ℕ → cocycles φ} (hf : Basis E φ rs xs J D.zs f) (u : Vec) :
    AdmC μ ν (valM D.zs.length (fun j => (QuotientAddGroup.mk (f j) : Classes φ)) u) ↔ good (rs.length+1) L e RM RV (mkv mb u) = true := by
  rw [class_val,admC_mk]
  set f0 := ∑ j ∈ Finset.range D.zs.length, (row u j).val • f j
  set Ds := (asks rs gs c (c::us)).map fun p => diff p.2 with hDs
  have hlen : Ds.length = L := by rw [hDs,List.length_map,H.len]
  have h1 := lift_list S.fits (hf.value S (row u)) Ds
  rw [hlen,H.ua] at h1
  have hbit (η : A →+ ZMod 2) (p : ℕ) (hp : Reads E η p) (k : ℕ) (hk : k < (asks rs gs c (c::us)).length) :
      η (ev O J (tl rs xs f0) (diff (asks rs gs c (c::us))[k].2)) = ∑ j ∈ Finset.range D.zs.length, psi (row u j) *
        mbit ((comb (acols N L UA) (D.zs.getD j (0,0)).1 (D.zs.getD j (0,0)).2).1 >>> (L*p)) k := by
    have h2 := h1 k (H.len ▸ hk)
    have h3 : listVal O J (tl rs xs f0) Ds k = ev O J (tl rs xs f0) (diff (asks rs gs c (c::us))[k].2) := by
      simp [listVal,hDs,hk]
    rw [← h3,← h2,hp.2,lin_lin,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    have : ∀ a b : Bool, psi (lift4 a b) = if a then (1 : ZMod 2) else 0 := by decide
    simp only [mbit,Nat.testBit_shiftRight]
    exact this _ _
  simp only [rawOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
  have hb (R : List ℕ) (k : ℕ) (y : ZMod 2) (hy : y = mbit (mkv R (mkv mb u,0)) k) : (mkv R (mkv mb u,0)).testBit k = true ↔ y ≠ 0 := by
    rw [hy,mbit]; cases (mkv R (mkv mb u,0)).testBit k <;> simp
  have hmod {a b n k : ℕ} (hab : a % 2^n = b % 2^n) (hk : k < n) : mbit a k = mbit b k := by
    have := congrArg (fun z => z.testBit k) hab
    simp only [Nat.testBit_mod_two_pow,hk,decide_true,Bool.true_and] at this
    simp only [mbit,this]
  rw [good,← H.len]
  refine adm_asks S.frame T H.low B f0 H.same H.flat e _ _ (fun k hk => hb _ _ _ ?_) (fun k hk hw => hb _ _ _ ?_) (fun k hk => ?_)
  · rw [hbit μ pm hpm k hk,mkv_comp,hl]
    exact Finset.sum_congr rfl fun j hj => by rw [hmod (h j (Finset.mem_range.mp hj)).1 (H.len ▸ hk)]
  · rw [hbit ν pn hpn k hk,mkv_comp,hl]
    exact Finset.sum_congr rfl fun j hj => by rw [hmod (h j (Finset.mem_range.mp hj)).2 hw]
  · rw [← H.ex,bits_test,getD_map _ _ _ hk]

/-! ### Kette der Paare -/

/-- Rechendaten eines Paars (α,β): Codes von α⁻¹(x_i), Matrix von β, Matrix auf H², Index. -/
structure Turn where
  ns : List ℕ
  B : ℕ → ℕ → ℕ
  T : List Vec
  p : ℕ

/-- Ein Paar passt zu seinen Daten. -/
def Fit (E : Md A) (rs : Code) (xs : List Q) (t : Turn) (g : pairs φ × ℕ) : Prop :=
  xs.map g.1.val.1.symm = t.ns.map (PC.word xs) ∧ FitsOut E g.1.val.2.toAddMonoidHom t.B ∧ t.p = g.2

theorem model_finite {M : Type} [AddCommGroup M] {n a : ℕ} {f : ℕ → M} (hM : Model M n a f) : Finite M := by
  refine Finite.of_surjective (fun x : Fin n → ZMod 4 => ∑ j : Fin n, (x j).val • f j) fun y => ?_
  obtain ⟨u,rfl⟩ := hM.surj y
  exact ⟨fun j => row u j,by rw [valM,Finset.sum_range]⟩

theorem keeps_of {Γ M : Type} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M] {n a : ℕ} {f : ℕ → M} {ρ : M →+ (ℕ → ZMod 2)} {K : Sect}
    (H : Marked M n a f ρ K) {T : List Vec} {g : Γ} (h : Acts n f T g)
    (hk : ∀ i < K.ks.length, mkv K.mb (comb T (K.ks.getD i (0,0)).1 (K.ks.getD i (0,0)).2) = 0) : Keeps ρ g := by
  have : Finite M := model_finite H.model
  have h1 : ∀ x, ρ x = 0 → ρ (g•x) = 0 := by
    intro x hx
    obtain ⟨c,rfl⟩ := H.span x hx
    rw [comb_sum H.model.four,Finset.smul_sum,map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have e : ∀ (k : ℕ) (y : M), g • (k • y) = k • (g • y) := fun k y => map_nsmul (DistribSMul.toAddMonoidHom M g) k y
    rw [e,map_nsmul,← h.comb H.model,H.val,hk i (Finset.mem_range.mp hi),mbit_zero,smul_zero]
  intro x
  refine ⟨h1 x,fun hx => ?_⟩
  -- injektiv auf dem endlichen Kern, also surjektiv
  let θ : ρ.ker → ρ.ker := fun x => ⟨g•x.1,h1 _ x.2⟩
  have hθ : Function.Injective θ := fun x y h => Subtype.ext (MulAction.injective g (congrArg Subtype.val h))
  obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp hθ) ⟨g•x,hx⟩
  have : y.1 = x := MulAction.injective g (congrArg Subtype.val hy)
  exact this ▸ y.2

/-- Einmal je Paar zu prüfen: Matrizen, Markenkern. -/
def turnsOk (N : Act) (J : ℕ) (D : Dat) (K : Sect) (ts : List (List UC × Turn)) : Bool :=
  ts.all fun t => turnOk N J D t.1 t.2.B t.2.T && (List.range K.ks.length).all fun i =>
    let z := K.ks.getD i (0,0); Nat.beq (mkv K.mb (comb t.2.T z.1 z.2)) 0

/-- Eine Marke mit Zustand und Tafeleintrag. -/
structure Spot where
  y : ℕ
  cs : List (Option (List ℕ))
  O : List ℕ
  K : Sect
  key : List ℕ
  c : ℕ

/-- Hauptsatz je Paar. -/
theorem pair_cnt (S : Sp E O N φ rs xs gs J m UP UB D) (T : Tri φ μ ν) {c L e pm pn : ℕ} {us : List ℕ} {UA : List UC}
    (H : Base2 rs gs J c us L e UA)
    (B : Base Q (PC.word xs (2^c)) {x | ∃ u ∈ c::us, x = PC.word xs (2^u)} {x | x ∈ xs})
    (hpm : Reads E μ pm) (hpn : Reads E ν pn) (K : Sect) (RM RV : List ℕ) (h1 : subOk D.zs.length D.a K = true)
    (h2 : rawOk N J L (rs.length+1) pm pn UA D.zs K.mb RM RV = true)
    (ts : List (List UC × Turn)) (hU : ∀ t ∈ ts, Turn1 rs gs t.2.ns J t.1) (ht : turnsOk N J D K ts = true)
    (ps : List (pairs φ × ℕ)) (hps : List.Forall₂ (fun t g => Fit E rs xs t.2 g) ts ps) (hp : Prim ps)
    (l : List Spot) (hK : ∀ s ∈ l, subOk D.zs.length D.a s.K = true ∧ s.K.k = K.k ∧ s.K.mb = K.mb)
    (h3 : l.all (fun s => spot (ts.map fun t => (t.2.T,t.2.p)) s.K s.y s.cs s.key s.O) = true)
    (h4 : ∀ s ∈ l, St s.K.ks.length s.K.a (s.key.map (dec s.K.ks.length (s.K.ks.length+s.K.a))) s.c)
    (h5 : coverOk K.k (good (rs.length+1) L e RM RV) (l.map fun s => (s.y,s.O,s.c)) = true) :
    Cnt (cl (ps.map Prod.fst)) {x : Classes φ | AdmC μ ν x} (l.map Spot.c).sum := by
  obtain ⟨f,hf⟩ := S.basis
  have hM := S.model hf
  obtain ⟨ρ,hρ⟩ := model_hom hM fun j => mbit (K.mb.getD j 0)
  have HM : Marked (Classes φ) D.zs.length D.a _ ρ K := ⟨hM,subF h1,hρ⟩
  simp only [turnsOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at ht
  have hr : Reps HM.calcs (ts.map fun t => (t.2.T,t.2.p)) ps := by
    rw [Reps,List.forall₂_map_left_iff]
    clear h3 h4 h5 hp
    induction hps with
    | nil => exact .nil
    | @cons t g ts ps h _ ih =>
      refine .cons ⟨?_,h.2.2⟩ (ih (fun t ht => hU t (List.mem_cons_of_mem _ ht)) fun t h => ht t (List.mem_cons_of_mem _ h))
      have a1 := ht t List.mem_cons_self
      have a2 := S.acts hf g.1 t.2.ns g.1.val.2.toAddMonoidHom t.2.B t.1 t.2.T h.2.1 (fun _ => rfl) h.1 (hU t List.mem_cons_self) a1.1
      exact ⟨a2,keeps_of HM a2 a1.2⟩
  have key := HM.count hr (good (rs.length+1) L e RM RV) (l.map fun s => (s.y,s.O,s.c)) h5 (by
    intro p hq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    have h6 := List.all_eq_true.mp h3 s hs
    obtain ⟨k1,k2,k3⟩ := hK s hs
    have HS : Marked (Classes φ) D.zs.length D.a _ ρ s.K := ⟨hM,subF k1,by rw [k3]; exact hρ⟩
    have h7 := HS.spot_cnt (es := ts.map fun t => (t.2.T,t.2.p)) hr hp h6 (h4 s hs)
    rw [k2] at h7
    refine ⟨?_,h7⟩
    unfold spot at h6
    split at h6
    · cases h6
    · simp only [Bool.and_eq_true,Nat.blt_eq] at h6; rw [← k2]; exact h6.1)
  rw [List.map_map] at key
  refine Eq.mp (congrArg (fun S => Cnt _ S _) ?_) key
  ext x
  obtain ⟨u,rfl⟩ := hM.surj x
  change _ ↔ AdmC μ ν _
  rw [adm_mark S T H B hpm hpn HM.ok.l1 h2 hf u]
  constructor
  · rintro ⟨b,hb,h7,h8⟩
    rw [HM.val] at h8
    rw [mbit_inj (HM.lt u) hb h8]; exact h7
  · intro h7; exact ⟨_,HM.lt u,h7,HM.val u⟩

end Gruppen2048.Fifth.Sym
