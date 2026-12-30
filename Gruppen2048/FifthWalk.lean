module

public import Gruppen2048.FifthDescent
public import Gruppen2048.FifthRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Berechenbarer Bahnenabstieg: Vektoren (lo,hi) stehen für Σ (lo_j+2hi_j) f_j in einem Modul mit 4M = 0.
Die Kette durchläuft erst die Bits lo_0,…,lo_{n-1}, dann hi_0,…,hi_{a-1}. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Descent

abbrev Vec := ℕ × ℕ
/-- Zeilen der Bilder der Basis und Verschiebung des laufenden Vertreters. -/
abbrev Elt := List Vec × Vec

def comb : List Vec → ℕ → ℕ → Vec
  | [],_,_ => (0,0)
  | r::rs,lo,hi =>
    let t := comb rs (lo >>> 1) (hi >>> 1)
    let t := bif lo.testBit 0 then plus t r else t
    bif hi.testBit 0 then plus t (0,r.1) else t

def comp (e x : Elt) : Elt := (x.1.map fun r => comb e.1 r.1 r.2,plus (comb e.1 x.2.1 x.2.2) e.2)
def minus (u : Vec) : Vec := (u.1,u.2 ^^^ u.1)
def tb (n L : ℕ) (u : Vec) : Bool := bif Nat.blt L n then u.1.testBit L else u.2.testBit (L-n)
def lev (n L : ℕ) : Vec := bif Nat.blt L n then (2^L,0) else (0,2^(L-n))
def adv (f : Vec) (e : Elt) : Elt := (e.1,plus e.2 (plus (comb e.1 f.1 f.2) (minus f)))

/-- Zahl der zulässigen Bahnen. -/
def walk (n : ℕ) (ok : Vec → Bool) : ℕ → ℕ → List Elt → Vec → ℕ
  | 0,_,_,m => bif ok m then 1 else 0
  | k+1,L,es,m =>
    bif Nat.beq L n && !ok m then 0 else
    match red (fun e : Elt => tb n L e.2) comp es with
    | (some _,es') => walk n ok k (L+1) es' m
    | (none,es') => walk n ok k (L+1) es' m +
        walk n ok k (L+1) (es'.map (adv (lev n L))) (plus m (lev n L))

variable {Γ M : Type} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M]

def valM (n : ℕ) (f : ℕ → M) (u : Vec) : M := ∑ j ∈ Finset.range n, (row u j).val • f j

section Val

variable {n : ℕ} {f : ℕ → M} (four : ∀ x : M, 4 • x = 0)
include four

theorem val_add_smul (x y : ZMod 4) (a : M) : (x+y).val • a = x.val • a + y.val • a := by
  rw [ZMod.val_add,← add_smul]
  conv_rhs => rw [← Nat.div_add_mod (x.val+y.val) 4,add_smul,mul_comm,mul_smul,four,smul_zero,zero_add]

theorem valM_plus (u w : Vec) : valM n f (plus u w) = valM n f u + valM n f w := by
  simp only [valM,row_plus,Pi.add_apply,val_add_smul four,Finset.sum_add_distrib]

omit four in
theorem valM_zero : valM n f (0,0) = 0 := Finset.sum_eq_zero fun j _ => by simp [row,lift4]

theorem valM_twice (u : Vec) : valM n f (0,u.1) = valM n f u + valM n f u := by
  simp only [valM,← Finset.sum_add_distrib,← val_add_smul four]
  exact Finset.sum_congr rfl fun j _ => by rw [show row (0,u.1) = _ from row_twice u,Pi.add_apply]

theorem valM_minus (u : Vec) : valM n f (minus u) = - valM n f u := by
  rw [eq_neg_iff_add_eq_zero,← valM_plus four]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : row (plus (minus u) u) j = 0 := by
    simp only [row,plus,minus,Nat.testBit_xor,Nat.testBit_and]
    cases u.1.testBit j <;> cases u.2.testBit j <;> decide
  rw [this]; simp

omit four in
theorem valM_unit {j : ℕ} (h : j < n) : valM n f (2^j,0) = f j := by
  rw [valM,Finset.sum_eq_single j]
  · simp only [row,Nat.testBit_two_pow_self,Nat.zero_testBit]
    change 1 • f j = f j; simp
  · intro k _ hk
    simp only [row,Nat.testBit_two_pow_of_ne hk.symm,Nat.zero_testBit]
    change 0 • f k = 0; simp
  · intro h'; exact absurd (Finset.mem_range.mpr h) h'

/-- Matrix mal Vektor. -/
theorem comb_sum : ∀ (T : List Vec) (lo hi : ℕ),
    valM n f (comb T lo hi) = ∑ j ∈ Finset.range T.length, (row (lo,hi) j).val • valM n f (T.getD j (0,0))
  | [],_,_ => by simp [comb,valM_zero]
  | r::T,lo,hi => by
    rw [List.length_cons,Finset.sum_range_succ']
    have ih := comb_sum T (lo >>> 1) (hi >>> 1)
    have hs (j : ℕ) : row (lo >>> 1,hi >>> 1) j = row (lo,hi) (j+1) := by
      simp [row,Nat.testBit_shiftRight,add_comm]
    simp only [hs] at ih
    simp only [List.getD_cons_succ,List.getD_cons_zero,← ih,comb]
    have h0 : row (lo,hi) 0 = lift4 (lo.testBit 0) (hi.testBit 0) := rfl
    rw [h0]
    cases lo.testBit 0 <;> cases hi.testBit 0 <;> simp only [cond_true,cond_false]
    · change _ = _ + 0 • _; simp
    · change valM n f (plus _ _) = _ + 2 • _; rw [valM_plus four,valM_twice four,two_smul]
    · change valM n f (plus _ _) = _ + 1 • _; rw [valM_plus four,one_smul]
    · change valM n f (plus (plus _ _) _) = _ + 3 • _
      rw [valM_plus four,valM_plus four,valM_twice four,succ_nsmul',two_smul,add_assoc]

end Val

/-- Rechenmodell des Moduls: Erzeuger f_0,…,f_{n-1}, davon die ersten a von der Ordnung 4. -/
structure Model (M : Type) [AddCommGroup M] (n a : ℕ) (f : ℕ → M) : Prop where
  four : ∀ x : M, 4 • x = 0
  le : a ≤ n
  two : ∀ j < n, a ≤ j → f j + f j = 0
  inj : ∀ u w : Vec, valM n f u = valM n f w → ∀ L < n+a, tb n L u = tb n L w
  surj : ∀ x : M, ∃ u : Vec, valM n f u = x

/-- g wirkt auf der Basis durch die Zeilen T. -/
def Acts (n : ℕ) (f : ℕ → M) (T : List Vec) (g : Γ) : Prop :=
  T.length = n ∧ ∀ j < n, g • f j = valM n f (T.getD j (0,0))

/-- Die Zeilen erhalten die Kette. -/
def stable (n a : ℕ) (T : List Vec) : Bool := (List.range (n+a)).all fun L =>
  let u := comb T (lev n L).1 (lev n L).2
  (List.range L).all fun i => !tb n i u

variable {n a : ℕ} {f : ℕ → M}

theorem Acts.comb (hM : Model M n a f) {T : List Vec} {g : Γ} (h : Acts n f T g) (u : Vec) :
    valM n f (comb T u.1 u.2) = g • valM n f u := by
  rw [comb_sum hM.four,valM,Finset.smul_sum,h.1]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← h.2 j (Finset.mem_range.mp hj),smul_nsmul_comm]
where
  smul_nsmul_comm {k : ℕ} {g : Γ} {x : M} : k • (g • x) = g • (k • x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,succ_nsmul,smul_add,ih]

theorem tb_lo {L : ℕ} (h : L < n) (u : Vec) : tb n L u = u.1.testBit L := by
  have : Nat.blt L n = true := Nat.blt_eq.mpr h
  simp [tb,this]
theorem tb_hi (j : ℕ) (u : Vec) : tb n (n+j) u = u.2.testBit j := by
  have : Nat.blt (n+j) n = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
  simp [tb,this]
theorem lev_lo {L : ℕ} (h : L < n) : lev n L = (2^L,0) := by
  have : Nat.blt L n = true := Nat.blt_eq.mpr h
  simp [lev,this]
theorem lev_hi (j : ℕ) : lev n (n+j) = (0,2^j) := by
  have : Nat.blt (n+j) n = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
  simp [lev,this]

/-- Verschwinden der ersten L Bits. -/
def Low (n a L : ℕ) (u : Vec) : Prop := ∀ i < L, i < n+a → tb n i u = false

theorem Low.plus {L : ℕ} {u w : Vec} (hu : Low n a L u) (hw : Low n a L w) (ha : a ≤ n) : Low n a L (plus u w) := by
  intro i hi hin
  by_cases h : i < n
  · have h1 := hu i hi hin; have h2 := hw i hi hin
    rw [tb_lo h] at *
    simp [Fifth.plus,h1,h2]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have h1 := hu _ hi hin; have h2 := hw _ hi hin
    rw [tb_hi] at *
    have h3 := hu j (by omega) (by omega)
    rw [tb_lo (by omega)] at h3
    simp [Fifth.plus,h1,h2,h3]

theorem Low.minus {L : ℕ} {u : Vec} (hu : Low n a L u) (ha : a ≤ n) : Low n a L (minus u) := by
  intro i hi hin
  by_cases h : i < n
  · have h1 := hu i hi hin
    rw [tb_lo h] at *
    exact h1
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have h1 := hu _ hi hin
    have h3 := hu j (by omega) (by omega)
    rw [tb_lo (by omega)] at h3
    rw [tb_hi] at *
    simp [Descent.minus,h1,h3]

/-- Die Kette. -/
def chainF (hM : Model M n a f) (L : ℕ) : AddSubgroup M where
  carrier := {x | ∃ u, valM n f u = x ∧ Low n a L u}
  zero_mem' := ⟨(0,0),valM_zero,fun i _ _ => by simp [tb]⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl,hu⟩ ⟨w,rfl,hw⟩
    exact ⟨plus u w,valM_plus hM.four u w,hu.plus hw hM.le⟩
  neg_mem' := by
    rintro _ ⟨u,rfl,hu⟩
    exact ⟨minus u,valM_minus hM.four u,hu.minus hM.le⟩

theorem mem_chain (hM : Model M n a f) (L : ℕ) (u : Vec) : valM n f u ∈ chainF hM L ↔ Low n a L u := by
  constructor
  · rintro ⟨w,hw,hl⟩ i hi hin
    rw [← hM.inj w u hw i hin]; exact hl i hi hin
  · exact fun h => ⟨u,rfl,h⟩

def levF (n a : ℕ) (f : ℕ → M) (L : ℕ) : M := if L < n+a then valM n f (lev n L) else 0

theorem tb_lev {L i : ℕ} : tb n i (lev n L) = decide (i = L) := by
  by_cases hi : i < n <;> by_cases hL : L < n
  · rw [tb_lo hi,lev_lo hL,Nat.testBit_two_pow]; simp [eq_comm]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hL)
    rw [tb_lo hi,lev_hi]; simp; omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
    rw [tb_hi,lev_lo hL]; simp; omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hL)
    rw [tb_hi,lev_hi,Nat.testBit_two_pow]; simp [eq_comm]

/-- Zerlegung eines Vektors mit verschwindenden ersten L Bits. -/
theorem low_step {L : ℕ} {u : Vec} (hu : Low n a L u) (ha : a ≤ n) (hL : L < n+a) :
    Low n a (L+1) u ∨ Low n a (L+1) (plus u (minus (lev n L))) := by
  cases h : tb n L u
  · refine .inl fun i hi hin => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · exact hu i h1 hin
    · exact h
  · refine .inr fun i hi hin => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · refine (hu.plus (Low.minus (fun k hk _ => ?_) ha) ha) i h1 hin
      rw [tb_lev]; exact decide_eq_false (by omega)
    · by_cases h1 : i < n
      · rw [tb_lo h1] at *
        simp [plus,minus,lev_lo h1,h]
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h1)
        rw [tb_hi] at *
        simp [plus,minus,lev_hi,h]

theorem flag_of (hM : Model M n a f) (l : List Γ) (hl : cl l = ⊤) [Finite M]
    (hs : ∀ g ∈ l, ∃ T, Acts n f T g ∧ stable n a T = true) : Flag Γ (chainF hM) (levF n a f) := by
  have hstep : ∀ L, chainF hM (L+1) ≤ chainF hM L := by
    rintro L _ ⟨u,rfl,hu⟩; exact ⟨u,rfl,fun i hi => hu i (by omega)⟩
  have hlast : ∀ L, ¬ L < n+a → chainF hM L ≤ chainF hM (L+1) := by
    rintro L hL _ ⟨u,rfl,hu⟩; exact ⟨u,rfl,fun i _ hin => hu i (by omega) hin⟩
  have hmem : ∀ L, levF n a f L ∈ chainF hM L := by
    intro L; rw [levF]; split
    · exact (mem_chain hM L _).mpr fun i hi _ => by rw [tb_lev]; exact decide_eq_false (by omega)
    · exact zero_mem _
  have hd : ∀ L, ∀ u ∈ chainF hM L, u ∈ chainF hM (L+1) ∨ u - levF n a f L ∈ chainF hM (L+1) := by
    rintro L _ ⟨u,rfl,hu⟩
    by_cases hL : L < n+a
    · refine (low_step hu hM.le hL).imp (fun h => ⟨u,rfl,h⟩) fun h => ⟨_,?_,h⟩
      rw [valM_plus hM.four,valM_minus hM.four,levF,if_pos hL,sub_eq_add_neg]
    · exact .inl (hlast L hL ⟨u,rfl,hu⟩)
  -- Stabilität unter einem Erzeuger, von oben nach unten
  have gen : ∀ g ∈ l, ∀ k L, L + k = n+a → ∀ u ∈ chainF hM L, g•u ∈ chainF hM L := by
    intro g hg k
    obtain ⟨T,hT,hc⟩ := hs g hg
    have hc' : ∀ L < n+a, g • levF n a f L ∈ chainF hM L := by
      intro L hL
      rw [levF,if_pos hL,← hT.comb hM]
      refine (mem_chain hM L _).mpr fun i hi _ => ?_
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc L (List.mem_range.mpr hL)) i (List.mem_range.mpr hi)
      simpa using h1
    induction k with
    | zero =>
      rintro L hL _ ⟨u,rfl,hu⟩
      have : valM n f u = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj := Finset.mem_range.mp hj
        have h1 := hu j (by omega) (by omega)
        rw [tb_lo hj] at h1
        by_cases hja : j < a
        · have h2 := hu (n+j) (by omega) (by omega)
          rw [tb_hi] at h2
          simp [row,h1,h2,lift4]
        · have h2 := hM.two j hj (by omega)
          simp only [row,h1]
          cases u.2.testBit j
          · simp [lift4]
          · change 2 • f j = 0; rw [two_smul,h2]
      rw [this,smul_zero]; exact zero_mem _
    | succ k ih =>
      intro L hL u hu
      rcases hd L u hu with h | h
      · exact hstep L (ih (L+1) (by omega) u h)
      · have := add_mem (hstep L (ih (L+1) (by omega) _ h)) (hc' L (by omega))
        rwa [smul_sub,sub_add_cancel] at this
  have genAll : ∀ g ∈ l, ∀ L, ∀ u ∈ chainF hM L, g•u ∈ chainF hM L := by
    intro g hg L u hu
    by_cases hL : L ≤ n+a
    · exact gen g hg (n+a-L) L (by omega) u hu
    · have e : ∀ x, x ∈ chainF hM (n+a) ↔ x ∈ chainF hM L := by
        intro x
        constructor
        · rintro ⟨w,rfl,hw⟩; exact ⟨w,rfl,fun i _ hin => hw i hin hin⟩
        · rintro ⟨w,rfl,hw⟩; exact ⟨w,rfl,fun i hi hin => hw i (by omega) hin⟩
      exact (e _).mp (gen g hg 0 (n+a) rfl u ((e u).mpr hu))
  refine ⟨hstep,hmem,fun L h => ?_,hd,fun g L => ?_⟩
  · by_cases hL : L < n+a
    · exfalso
      rw [levF,if_pos hL] at h
      have := (mem_chain hM _ _).mp h L (Nat.lt_succ_self L) hL
      rw [tb_lev] at this; simp at this
    · exact hlast L hL
  · have hg : g ∈ cl l := hl ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun g _ => ∀ u ∈ chainF hM L, g•u ∈ chainF hM L)
      (fun x hx => genAll x hx L) (fun u hu => by rwa [one_smul])
      (fun x y _ _ hx hy u hu => by rw [mul_smul]; exact hx _ (hy u hu)) (fun x _ hx u hu => ?_) hg
    -- endliche Menge: injektiv, also surjektiv
    let φ : chainF hM L → chainF hM L := fun u => ⟨x•u.1,hx u u.2⟩
    have hφ : Function.Injective φ := fun a b h => Subtype.ext (smul_left_cancel x (congrArg Subtype.val h))
    obtain ⟨⟨w,hw⟩,h⟩ := (Finite.injective_iff_surjective.mp hφ) ⟨u,hu⟩
    have h : x•w = u := congrArg Subtype.val h
    rwa [← h,inv_smul_smul]

/-- Rechenelement e gehört zu g am Vertreter m. -/
def Rep (n : ℕ) (f : ℕ → M) (m : Vec) (e : Elt) (g : Γ) : Prop :=
  Acts n f e.1 g ∧ valM n f e.2 = g • valM n f m - valM n f m

theorem Rep.comp (hM : Model M n a f) {m : Vec} {e x : Elt} {g h : Γ} (he : Rep n f m e g) (hx : Rep n f m x h) :
    Rep n f m (comp e x) (g*h) := by
  refine ⟨⟨by rw [Descent.comp,List.length_map,hx.1.1],fun j hj => ?_⟩,?_⟩
  · have hj' : j < x.1.length := hx.1.1.symm ▸ hj
    rw [mul_smul,hx.1.2 j hj,← he.1.comb hM]
    simp [Descent.comp,List.getD_eq_getElem?_getD,hj']
  · rw [Descent.comp,valM_plus hM.four,he.1.comb hM,hx.2,he.2,mul_smul,smul_sub]; abel

theorem Rep.adv (hM : Model M n a f) {m : Vec} {e : Elt} {g : Γ} (he : Rep n f m e g) (v : Vec) :
    Rep n f (plus m v) (adv v e) g := by
  refine ⟨he.1,?_⟩
  rw [Descent.adv,valM_plus hM.four,valM_plus hM.four,valM_minus hM.four,he.1.comb hM,he.2,
    valM_plus hM.four,smul_add]; abel

theorem walk_count (hM : Model M n a f) (hF : Flag Γ (chainF hM) (levF n a f)) {ok : Vec → Bool} {Q : M → Prop}
    (hQ : ∀ (g : Γ) y, Q (g•y) ↔ Q y) (hok : ∀ u, ok u = true ↔ Q (valM n f u))
    (hlo : ∀ u w : Vec, (∀ j < n, u.1.testBit j = w.1.testBit j) → ok u = ok w) :
    ∀ (k L : ℕ) (es : List Elt) (gs : List Γ) (m : Vec), L + k = n+a → List.Forall₂ (Rep n f m) es gs →
      Half gs → cl gs ≤ hF.fix L (valM n f m) →
      Count (cl gs) (block (chainF hM) Q L (valM n f m)) (walk n ok k L es m)
  | 0,L,es,gs,m,hL,_,_,_ => by
    have hz : ∀ y, y - valM n f m ∈ chainF hM L ↔ y = valM n f m := by
      intro y
      constructor
      · rintro ⟨u,hu,hl⟩
        have : valM n f u = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj := Finset.mem_range.mp hj
          have h1 := hl j (by omega) (by omega)
          rw [tb_lo hj] at h1
          by_cases hja : j < a
          · have h2 := hl (n+j) (by omega) (by omega)
            rw [tb_hi] at h2
            simp [row,h1,h2,lift4]
          · have h2 := hM.two j hj (by omega)
            simp only [row,h1]
            cases u.2.testBit j
            · simp [lift4]
            · change 2 • f j = 0; rw [two_smul,h2]
        exact sub_eq_zero.mp (hu.symm.trans this)
      · rintro rfl; rw [sub_self]; exact zero_mem _
    rw [walk]
    cases h : ok m
    · exact Count.empty _ fun x hx => by
        have := (hz x).mp hx.1 ▸ hx.2
        rw [(hok m).mpr this] at h; exact Bool.false_ne_true h.symm
    · exact Count.single _ (valM n f m) fun x => by
        constructor
        · exact fun hx => (hz x).mp hx.1
        · rintro rfl; exact ⟨(hz _).mpr rfl,(hok m).mp h⟩
  | k+1,L,es,gs,m,hL,hr,hh,hfix => by
    rw [walk]
    cases hp : (Nat.beq L n && !ok m)
    case true =>
      rw [cond_true]
      rw [Bool.and_eq_true] at hp
      have hLn : L = n := Nat.eq_of_beq_eq_true hp.1
      refine Count.empty _ fun x hx => ?_
      obtain ⟨u,hu,hl⟩ := hx.1
      have h1 : valM n f (plus u m) = x := by rw [valM_plus hM.four,hu,sub_add_cancel]
      have h2 : ok (plus u m) = ok m := hlo _ _ fun j hj => by
        have := hl j (by omega) (by omega)
        rw [tb_lo hj] at this
        simp [plus,this]
      have h3 := (hok (plus u m)).mpr (h1 ▸ hx.2)
      rw [h2] at h3
      simp [h3] at hp
    case false =>
      rw [cond_false]
      have hL' : L < n+a := by omega
      have hlv : levF n a f L = valM n f (lev n L) := if_pos hL'
      obtain ⟨gs',h1,h2,h3⟩ := red_spec (fun e : Elt => tb n L e.2) comp (Rep n f m) (hF.fix L (valM n f m))
        (hF.fix (L+1) (valM n f m)) (fun e g he hg => by
          change _ ↔ g • valM n f m - valM n f m ∈ chainF hM (L+1)
          have hg : g • valM n f m - valM n f m ∈ chainF hM L := hg
          rw [← he.2] at hg ⊢
          rw [mem_chain] at hg ⊢
          constructor
          · intro h i hi hin
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
            · exact hg i h1 hin
            · exact h
          · exact fun h => h L (Nat.lt_succ_self L) hL')
        (fun e g e' g' _ _ h h' => h.comp hM h') (fun g hg h hh hg' hh' => hF.fix_two hg hh hg' hh') es gs hr hh hfix
      rcases hq : red (fun e : Elt => tb n L e.2) comp es with ⟨_ | x,es'⟩
      · rw [hq] at h1 h3
        obtain ⟨rfl,h3⟩ := h3
        refine hF.split hQ h3 (fun hn => ?_) (walk_count hM hF hQ hok hlo k (L+1) es' gs' m (by omega) h1 h2 h3) ?_
        · rw [hlv] at hn
          have := (mem_chain hM _ _).mp hn L (Nat.lt_succ_self L) hL'
          rw [tb_lev] at this; simp at this
        · rw [hlv,← valM_plus hM.four]
          refine walk_count hM hF hQ hok hlo k (L+1) _ gs' _ (by omega) ?_ h2 ?_
          · rw [List.forall₂_map_left_iff]
            exact h1.imp fun _ _ h => h.adv hM _
          · intro g hg
            change g • valM n f (plus m (lev n L)) - valM n f (plus m (lev n L)) ∈ chainF hM (L+1)
            have e1 : g • valM n f (plus m (lev n L)) - valM n f (plus m (lev n L)) =
                (g • valM n f m - valM n f m) + (g • levF n a f L - levF n a f L) := by
              rw [valM_plus hM.four,hlv,smul_add]; abel
            rw [e1]
            refine add_mem (h3 hg) ?_
            -- die Gruppe wirkt auf der Schicht trivial
            have hmL := hF.mem L
            rcases hF.dich L _ (hF.stab g L _ hmL) with h5 | h5
            · exfalso
              have := hF.stab g⁻¹ (L+1) _ h5
              rw [inv_smul_smul,hlv] at this
              have := (mem_chain hM _ _).mp this L (Nat.lt_succ_self L) hL'
              rw [tb_lev] at this; simp at this
            · exact h5
      · rw [hq] at h1 h3
        obtain ⟨z,-,hz,hz',h3⟩ := h3
        refine hF.swap hQ hfix hz hz' ?_
        rw [← h3]
        exact walk_count hM hF hQ hok hlo k (L+1) es' gs' m (by omega) h1 h2 (h3.le.trans inf_le_right)

/-- Endsatz: Zahl der zulässigen Bahnen von Γ auf M. -/
theorem walk_orbits [Finite M] (hM : Model M n a f) (l : List Γ) (hl : cl l = ⊤) (hh : Half l) (Ts : List (List Vec))
    (hT : List.Forall₂ (Acts n f) Ts l) (hs : Ts.all (stable n a) = true) {ok : Vec → Bool} {Q : M → Prop}
    (hQ : ∀ (g : Γ) y, Q (g•y) ↔ Q y) (hok : ∀ u, ok u = true ↔ Q (valM n f u))
    (hlo : ∀ u w : Vec, (∀ j < n, u.1.testBit j = w.1.testBit j) → ok u = ok w) :
    Count (⊤ : Subgroup Γ) {y | Q y} (walk n ok (n+a) 0 (Ts.map fun T => (T,(0,0))) (0,0)) := by
  have hs' : ∀ g ∈ l, ∃ T, Acts n f T g ∧ stable n a T = true := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hg
    have hi' : i < Ts.length := hT.length_eq ▸ hi
    exact ⟨Ts[i],List.forall₂_iff_get.mp hT |>.2 i hi' hi,List.all_eq_true.mp hs _ (List.getElem_mem hi')⟩
  have hF := flag_of hM l hl hs'
  have hfix : cl l ≤ hF.fix 0 (valM n f (0,0)) := fun g _ => by
    change g • valM n f (0,0) - valM n f (0,0) ∈ chainF hM 0
    rw [valM_zero,smul_zero,sub_zero]; exact zero_mem _
  have := walk_count hM hF hQ hok hlo (n+a) 0 (Ts.map fun T => (T,(0,0))) l (0,0) (by omega) (by
    rw [List.forall₂_map_left_iff]
    exact hT.imp fun _ _ h => ⟨h,by rw [valM_zero,smul_zero,sub_zero]⟩) hh hfix
  rw [hl] at this
  have e : block (chainF hM) Q 0 (valM n f (0,0)) = {y | Q y} := by
    ext y
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨u,hu⟩ := hM.surj (y - valM n f (0,0))
    exact ⟨u,hu,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rwa [e] at this

end Gruppen2048.Fifth.Descent
