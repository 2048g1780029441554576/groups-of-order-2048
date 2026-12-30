module

public import Gruppen2048.FifthSplit
public import Gruppen2048.FifthDead
public import Gruppen2048.FifthLayer
public import Gruppen2048.FifthTable

/-! Alle Gruppen über einem Kern Q der Schichten [4,3,1] mit N₀ der Ordnung acht: Zählung über Labels. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State Fifth.Full LastPair ThirdSingle Chain
open scoped commutatorElement

/-! ### Ein Kern -/

/-- x_7 ist das Quadrat von w.1 ∈ P₁ (falls w.2 = 256) oder der Kommutator von w.1 mit w.2. -/
def climb (rs : Code) (w : ℕ × ℕ) : Bool := Nat.beq (w.1 % 2^4) 0 && bif Nat.beq w.2 256 then Nat.beq (PC.mul rs w.1 w.1) (2^7)
  else Nat.beq (PC.mul rs w.1 w.2) (PC.mul rs (2^7) (PC.mul rs w.2 w.1))

/-- Geprüfte Rohdaten eines Kerns. -/
structure Core (rs : Code) (gs : List ℕ) (J m : ℕ) (UP UB : List UC) (L e : ℕ) (UA : List UC) (w1 : List (List ℕ)) (w2 : ℕ × ℕ) : Prop where
  bounded : Bounded rs
  len : rs.length = 8
  gsv : gs = [0,1,2,3,4,4,4,4]
  small : J ≤ 40
  count : (relators rs (List.replicate 8 (1 : Multiplicative (ZMod 2)))).length = J
  base : Base1 rs gs J m UP UB
  base2 : Base2 rs gs J 7 [4,5,6] L e UA
  rel : relAll rs = true
  s1 : sinks rs 0 4 = true
  r1 : rises rs 0 4 w1 = true
  s2 : sinks rs 4 7 = true
  r2 : climb rs w2 = true
  s3 : sinks rs 7 8 = true
  r3 : rises rs 7 8 [] = true

variable {Q : Type} [Group Q] [Finite Q] {A : Type} [AddCommGroup A] {rs : Code} {xs : List Q} {gs : List ℕ} {J m L e : ℕ} {UP UB UA : List UC} {w1 : List (List ℕ)} {w2 : ℕ × ℕ}

section
variable (K : Core rs gs J m UP UB L e UA w1 w2) (hp : PC.Presents rs xs)
include K hp

theorem Core.series : series Q 1 = lastGens xs 4 ∧ series Q 2 = lastGens xs 7 ∧ series Q 3 = ⊥ := by
  have hl := K.len
  have h1 := series_step hp (j := 0) (by omega) (by omega) (last_zero hp).symm K.s1 w1 K.r1
  have h2 := series_step' hp (j := 1) (by omega) (by omega) h1 K.s2 fun i hi1 hi2 => by
    obtain rfl : i = 7 := by omega
    have hr := K.r2
    have hx := Relations.length hp.rels
    rw [climb,Bool.and_eq_true,Nat.beq_eq] at hr
    have hm : PC.word xs w2.1 ∈ Gruppen2048.series Q 1 := h1 ▸ last_word xs 4 (by omega) hr.1
    cases hb : Nat.beq w2.2 256
    · have hr2 := hr.2
      rw [hb,cond_false,Nat.beq_eq] at hr2
      have hr2 := congrArg (PC.word xs) hr2
      rw [hp.rels.word_mul,hp.rels.word_mul,hp.rels.word_mul,← mul_inv_eq_iff_eq_mul] at hr2
      rw [← hr2]
      have := br_mem hm (PC.word xs w2.2)
      rw [commutatorElement_def] at this
      rwa [mul_inv_rev,← mul_assoc]
    · have hr2 := hr.2
      rw [hb,cond_true,Nat.beq_eq] at hr2
      rw [← hr2,hp.rels.word_mul,← pow_two]; exact sq_mem hm
  have h3 := series_step hp (j := 2) (by omega) (by omega) h2 K.s3 [] K.r3
  have h4 := last_end hp
  rw [hl] at h4
  exact ⟨h1,h2,h3.trans h4⟩

theorem Core.strata : Strata xs 4 7 := by
  have hl := Relations.length hp.rels
  have := K.len
  exact ⟨(K.series hp).1,(K.series hp).2.1,by omega,by omega⟩

omit [Finite Q] in
theorem Core.word_ne {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : PC.word xs a = PC.word xs b) : a = b := by
  have e : 2^rs.length = 256 := by rw [K.len]; rfl
  have := hp.bij.1 (a₁ := ⟨a,e ▸ ha⟩) (a₂ := ⟨b,e ▸ hb⟩) h
  exact congrArg Fin.val this

theorem Core.baseQ : Base Q (PC.word xs (2^7)) {x | ∃ u ∈ 7::[4,5,6], x = PC.word xs (2^u)} {x | x ∈ xs} := by
  obtain ⟨h1,h2,h3⟩ := K.series hp
  have hl := Relations.length hp.rels
  have h8 := K.len
  have hc : PC.word xs (2^7) ∈ Gruppen2048.series Q 2 := by rw [h2]; exact last_word xs 7 (by omega) (by decide)
  have hsq : PC.word xs (2^7) * PC.word xs (2^7) = 1 := by
    have := sq_mem hc; rw [h3,Subgroup.mem_bot,pow_two] at this; exact this
  refine ⟨?_,?_,fun x => ⟨fun hx => ?_,?_⟩,fun h => ?_,hsq,h3⟩
  · have := last_zero hp; rwa [lastGens,List.drop_zero] at this
  · rw [h1,lastGens]
    congr 1; ext x
    simp only [Set.mem_setOf_eq]
    have hw (i : ℕ) (hi : i < xs.length) : PC.word xs (2^i) = xs[i] := PC.word_single xs i hi
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hi
      rw [List.getElem_drop,← hw (4+i) (by omega)]
      refine ⟨4+i,?_,rfl⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨u,hu,rfl⟩
      have h7 : 4 ≤ u ∧ u < 8 := by revert u; decide
      rw [hw u (by omega)]
      exact List.mem_iff_getElem.mpr ⟨u-4,by rw [List.length_drop]; omega,by rw [List.getElem_drop]; congr 1; omega⟩
  · rw [h2] at hx
    obtain ⟨m,hm,hm0,rfl⟩ := last_code hp 7 (by omega) hx
    rw [h8] at hm
    have : m = 0 ∨ m = 128 := by omega
    rcases this with rfl | rfl
    · exact .inl (PC.word_zero _)
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact hc
  · exact absurd (K.word_ne hp (a := 128) (b := 0) (by decide) (by decide) (h.trans (PC.word_zero _).symm)) (by decide)

omit [Finite Q] in
theorem Core.frame {t : Typ A} (h : t.Good) (y : ℕ) : Frame (t.op h (y%16) (y/16%16)) (t.phiL hp K.rel h y) rs xs gs J where
  bounded := K.bounded
  pres := hp
  len := by rw [K.gsv,K.len]; rfl
  small := K.small
  count := by
    rw [← K.count]; exact relators_length _ _ _ (by rw [Relations.length hp.rels,K.len,List.length_replicate])
  flags i hi hi' a := by
    have hl := Relations.length hp.rels
    have h8 := K.len
    have hgs := K.gsv
    subst hgs
    rw [phiL_apply,← PC.word_single xs i hi]
    simp only [fn,chi_word]
    have hb (p : ℕ) : par p (2^i) = (Nat.blt i 4 && p.testBit i) := by
      simp only [par,Nat.testBit_two_pow]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega
      rcases this with rfl | rfl | rfl | rfl | h4
      · simp [Nat.blt_eq]
      · simp [Nat.blt_eq]
      · simp [Nat.blt_eq]
      · simp [Nat.blt_eq]
      · have e (j : ℕ) (hj : j < 4) : decide (i = j) = false := by rw [decide_eq_false_iff_not]; omega
        rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]
        have : Nat.blt i 4 = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
        rw [this]; simp
    rw [hb,hb]
    by_cases h4 : i < 4
    · have hg : [0,1,2,3,4,4,4,4][i] = i := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [hg,Nat.blt_eq.mpr h4,Bool.true_and,Bool.true_and,actA,if_pos h4]; rfl
    · have hg : [0,1,2,3,4,4,4,4][i] = 4 := by
        have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      have hb4 : Nat.blt i 4 = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact h4
      rw [hg,hb4,Bool.false_and,Bool.false_and,actA,if_neg (by decide)]
      change a + t.zs (0*_+0*_) = a
      rw [zero_mul,zero_mul,add_zero,t.zs_zero,add_zero]

omit [Finite Q] K in
/-- Im flachen Fall ist χp nicht trivial. -/
theorem adm_ne (hr : relAll rs = true) {t : Typ A} (h : t.Good) (ht : t.tw = true) {y : ℕ} {f : cocycles (t.phiL hp hr h y)} (H : Adm f t.μ t.ν) : y%16 ≠ 0 := by
  intro h0
  have h1 : Gruppen2048.series (Ext f) 4 = ⊥ := by
    refine (series_succ_eq_bot_iff 3).mpr ⟨fun u hu => ?_,fun u hu => ?_⟩
    · rw [H.three] at hu
      rw [eq_inc f hu.1,pow_two,inc_inc,h.flat ht _ hu.2]; rfl
    · rw [H.three] at hu
      refine Subgroup.mem_center_iff.mpr fun g => ?_
      rw [← commutatorElement_eq_one_iff_mul_comm,eq_inc f hu.1,inc_br,phiL_apply]
      have hf : (fn hp hr y g.x).1 = 0 := by
        obtain ⟨n,hn⟩ := hp.exists_word_eq g.x
        rw [← hn]; change (chi hp hr (y%16) _).toAdd = 0
        rw [chi_word,h0]; simp [par,bz]
      have hu2 : t.μ u.a = 0 := hu.2
      rw [hf,hu2,zero_mul,mul_zero,add_zero,t.zs_zero,add_zero,sub_self]; rfl
  have h2 := (H.read t.z).2.mpr ⟨h.mz,h.nz⟩
  rw [h1,Subgroup.mem_bot] at h2
  exact h.z0 (inc_injective (f := f) h2)

omit [Finite Q] K in
theorem chi_ex (hr : relAll rs = true) (y : ℕ) (hy : y%16 ≠ 0) : ∃ x, (fn hp hr y x).1 = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, (y%16).testBit i = true := by
    by_contra hn
    push Not at hn
    exact hy (Nat.eq_of_testBit_eq fun i => by simpa using hn i)
  have h4 : i < 4 := by
    by_contra hn
    have : (y%16).testBit i = false := Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by decide)).trans_le (by
      calc 16 = 2^4 := rfl
        _ ≤ 2^i := Nat.pow_le_pow_right two_pos (not_lt.mp hn)))
    rw [this] at hi; cases hi
  refine ⟨PC.word xs (2^i),?_⟩
  change (chi hp hr (y%16) _).toAdd = 1
  rw [chi_word]
  have : par (y%16) (2^i) = true := by
    simp only [par,Nat.testBit_two_pow]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simpa using hi
  rw [this]; rfl

omit [Finite Q] K in
theorem tri_of (hr : relAll rs = true) {t : Typ A} (h : t.Good) {y : ℕ} (hy : t.tw = true → y%16 ≠ 0) : Tri (t.phiL hp hr h y) t.μ t.ν :=
  h.toCore.tri _ _ fun ht => chi_ex hp hr y (hy ht)

end

/-! ### Einträge: eine Labelbahn mit ihrer Anzahl -/

structure Entry where
  y : ℕ
  O : List ℕ
  n : ℕ

variable (hp : PC.Presents rs xs) (hr : relAll rs = true) {t : Typ A} (h : t.Good)

/-- Die zulässigen Kozykel über y, bis auf Isomorphie der Erweiterungen, sind n an der Zahl. -/
def LabCnt (y n : ℕ) : Prop := ∃ l : List (cocycles (t.phiL hp hr h y)), l.length = n ∧ (∀ f ∈ l, Adm (φ := t.phiL hp hr h y) f t.μ t.ν) ∧
  l.Pairwise (fun f f' : cocycles (t.phiL hp hr h y) => ¬ Nonempty (Ext f ≃* Ext f')) ∧
    ∀ f : cocycles (t.phiL hp hr h y), Adm f t.μ t.ν → ∃ f' ∈ l, Nonempty (Ext f' ≃* Ext f)

structure Entry.Ok (E : Entry) : Prop where
  dom : domB t.tw E.y = true
  orb : ∀ z, (∃ n ∈ E.O, lab hp hr t.tw n = z) ↔ ∃ g : Q ≃* Q, g • lab hp hr t.tw E.y = z
  odom : ∀ n ∈ E.O, domB t.tw n = true
  cnt : LabCnt hp hr h E.y E.n

omit [Finite Q] in
theorem lab_empty {y : ℕ} (hn : ∀ f : cocycles (t.phiL hp hr h y), ¬ Adm f t.μ t.ν) : LabCnt hp hr h y 0 :=
  ⟨[],rfl,by simp,.nil,fun f hf => absurd hf (hn f)⟩

/-- Die Gruppen über Q mit Modul t. -/
def Is (G : Type) [Group G] : Prop := ∃ y < 256, ∃ f : cocycles (t.phiL hp hr h y), Adm f t.μ t.ν ∧ Nonempty (Ext f ≃* G)

include hp in
omit [Finite Q] in
theorem ext_card (hx : rs.length = 8) {φ : Q →* AddAut A} (f : cocycles φ) : Nat.card (Ext f) = Nat.card A * 256 := by
  have e : Ext f ≃ A × Q := ⟨fun u => (u.a,u.x),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,← Nat.card_congr hp.indexEquiv,Nat.card_fin,hx]; rfl

def coverB (tw : Bool) (es : List Entry) : Bool := (List.range 256).all fun y => !domB tw y || es.any fun E => has E.O y
def apart : List Entry → Bool
  | [] => true
  | E::es => (es.all fun E' => !has E.O E'.y) && apart es

section
variable (B : Base Q (PC.word xs (2^7)) {x | ∃ u ∈ 7::[4,5,6], x = PC.word xs (2^u)} {x | x ∈ xs}) (hA : Nat.card A = 8) (hx : rs.length = 8)
include B hA hx

omit [Finite Q] hA hx in
theorem lab_iso {y y' : ℕ} {f : cocycles (t.phiL hp hr h y)} {f' : cocycles (t.phiL hp hr h y')} (H : Adm f t.μ t.ν) (H' : Adm f' t.μ t.ν)
    (e : Ext f ≃* Ext f') : ∃ α : Q ≃* Q, α • lab hp hr t.tw y = lab hp hr t.tw y' := by
  obtain ⟨α,β,h1,h2,h3⟩ := adm_iso B (tri_of hp hr h fun ht => adm_ne hp hr h ht H) (tri_of hp hr h fun ht => adm_ne hp hr h ht H') H H' e
  exact ⟨α,lab_of_compat hp hr h h1 h2 h3⟩

omit [Finite Q] in
theorem list_part : ∀ (es : List Entry), (∀ E ∈ es, E.Ok hp hr h) → apart es = true →
    ∃ l : List (Law 2048), l.length = (es.map Entry.n).sum ∧
      (∀ a ∈ l, ∃ E ∈ es, ∃ f : cocycles (t.phiL hp hr h E.y), Adm f t.μ t.ν ∧ Nonempty (Ext f ≃* Carrier a)) ∧
      l.Pairwise (fun a b => ¬ Nonempty (Carrier a ≃* Carrier b)) ∧
      ∀ E ∈ es, ∀ f : cocycles (t.phiL hp hr h E.y), Adm f t.μ t.ν → ∃ a ∈ l, Nonempty (Carrier a ≃* Ext f)
  | [],_,_ => ⟨[],rfl,by simp,.nil,by simp⟩
  | E::es,hE,hd => by
    simp only [apart,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at hd
    obtain ⟨l,l1,l2,l3,l4⟩ := list_part es (fun E' h' => hE E' (List.mem_cons_of_mem _ h')) hd.2
    have h0 := hE E List.mem_cons_self
    obtain ⟨k,k1,k2,k3,k4⟩ := h0.cnt
    have hrep (f : cocycles (t.phiL hp hr h E.y)) : ∃ a : Law 2048, Nonempty (Carrier a ≃* Ext f) := by
      have hc := ext_card hp hx f
      rw [hA] at hc
      have : Finite (Ext f) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
      exact represented _ hc
    choose r hr' using hrep
    refine ⟨k.map r ++ l,by rw [List.length_append,List.length_map,k1,l1,List.map_cons,List.sum_cons],?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
        exact ⟨E,List.mem_cons_self,f,k2 f hf,⟨(hr' f).some.symm⟩⟩
      · obtain ⟨E',hE',q⟩ := l2 a ha
        exact ⟨E',List.mem_cons_of_mem _ hE',q⟩
    · refine List.pairwise_append.mpr ⟨?_,l3,?_⟩
      · rw [List.pairwise_map]
        exact k3.imp fun {f f'} hn ⟨e⟩ => hn ⟨((hr' f).some.symm.trans e).trans (hr' f').some⟩
      · rintro a ha b hb ⟨e⟩
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
        obtain ⟨E',hE',f',hf',⟨e'⟩⟩ := l2 b hb
        obtain ⟨α,hα⟩ := lab_iso hp hr h B (k2 f hf) hf' (((hr' f).some.symm.trans e).trans e'.symm)
        obtain ⟨n,hn,hl⟩ := (h0.orb _).mpr ⟨α,hα⟩
        have := lab_inj hp hr (h0.odom n hn) (hE E' (List.mem_cons_of_mem _ hE')).dom hl
        have h5 := hd.1 E' hE'
        rw [this] at hn
        rw [has_iff.mpr hn] at h5; cases h5
    · intro E' hE' f hf
      rcases List.mem_cons.mp hE' with rfl | hE'
      · obtain ⟨f',hf',⟨e⟩⟩ := k4 f hf
        exact ⟨r f',List.mem_append_left _ (List.mem_map_of_mem hf'),⟨(hr' f').some.trans e⟩⟩
      · obtain ⟨a,ha,q⟩ := l4 E' hE' f hf
        exact ⟨a,List.mem_append_right _ ha,q⟩

omit [Finite Q] in
/-- Zählung zu einem Modul. -/
theorem part_list (hS : series Q 1 = lastGens xs 4) (es : List Entry) (hE : ∀ E ∈ es, E.Ok hp hr h) (hd : apart es = true) (hc : coverB t.tw es = true) :
    ∃ l : List (Law 2048), l.length = (es.map Entry.n).sum ∧ (∀ a ∈ l, Is hp hr h (Carrier a)) ∧
      l.Pairwise (fun a b => ¬ Nonempty (Carrier a ≃* Carrier b)) ∧
      ∀ (G : Type) [Group G], Is hp hr h G → ∃ a ∈ l, Nonempty (Carrier a ≃* G) := by
  obtain ⟨l,l1,l2,l3,l4⟩ := list_part hp hr h B hA hx es hE hd
  refine ⟨l,l1,fun a ha => ?_,l3,fun G _ hG => ?_⟩
  · obtain ⟨E,hE',f,hf⟩ := l2 a ha
    have := (hE E hE').dom
    simp only [domB,Bool.and_eq_true,Nat.blt_eq] at this
    exact ⟨E.y,this.1,f,hf⟩
  · obtain ⟨y,hy,f,hf,⟨e⟩⟩ := hG
    -- kanonisches Label
    have hcan : canon t.tw y < 256 ∧ domB t.tw (canon t.tw y) = true := by
      have ht := twn_lt y
      have htt : twn (twn y) = y := fn_inj hp hr (twn_lt _) hy (by rw [fn_twn,fn_twn,twist_twist])
      cases t.tw
      · simp only [domB,canon,cond_false,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]; exact ⟨hy,hy,trivial⟩
      · simp only [domB,canon,cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]
        rcases minOr y (twn y) with q | q
        · rw [q]; exact ⟨hy,hy,q⟩
        · rw [q,htt]; exact ⟨ht,ht,(Nat.min_comm _ _).trans q⟩
    have h1 := List.all_eq_true.mp hc _ (List.mem_range.mpr hcan.1)
    rw [hcan.2] at h1
    simp only [Bool.not_true,Bool.false_or,List.any_eq_true] at h1
    obtain ⟨E,hE',h2⟩ := h1
    obtain ⟨g,hg⟩ := ((hE E hE').orb _).mp ⟨_,has_iff.mp h2,lab_canon hp hr t.tw y⟩
    have hg' : g⁻¹ • lab hp hr t.tw y = lab hp hr t.tw E.y := by rw [← hg,inv_smul_smul]
    obtain ⟨β,b1,b2,b3,_⟩ := compat_of_lab hp hr h hg'
    obtain ⟨c1,c2⟩ := flag_iff b2 b3
    obtain ⟨f',hf',⟨e'⟩⟩ := adm_move g⁻¹ β b1 c1 c2 hf
    obtain ⟨a,ha,⟨e2⟩⟩ := l4 E hE' f' hf'
    exact ⟨a,ha,⟨(e2.trans e').trans e⟩⟩

end

/-! ### Rechnung je Label -/

section Live

variable (K : Core rs gs J m UP UB L e UA w1 w2)

/-- Bahn und Stabilisator eines Labels unter der ganzen Automorphismengruppe. -/
def runB (M : ℕ → ℕ → ℕ) (tw : Bool) (es : List (List ℕ × ℕ)) (y : ℕ) (cs : List (Option (List ℕ))) (O : List ℕ) (s : List (List ℕ × ℕ)) : Bool :=
  domB tw y && match run (mulE M) (fun e y => canon tw (Sym.move e y)) y es cs with
    | some (O',s') => decide (O' = O ∧ s' = s)
    | none => false

include K in
theorem label_run {M : ℕ → ℕ → ℕ} (hM : Rule rs xs M) {es : List (List ℕ × ℕ)}
    (hall : ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun (t : List ℕ × ℕ) g => Im xs t.1 g.1 ∧ t.2 = g.2) es gs ∧ Prim gs ∧ cl (gs.map Prod.fst) = ⊤)
    {tw : Bool} {y : ℕ} {cs : List (Option (List ℕ))} {O : List ℕ} {s : List (List ℕ × ℕ)} (h : runB M tw es y cs O s = true) :
    domB tw y = true ∧ (∀ z, (∃ n ∈ O, lab hp hr tw n = z) ↔ ∃ g : Q ≃* Q, g • lab hp hr tw y = z) ∧ (∀ n ∈ O, domB tw n = true) ∧
      ∃ ts : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun e g => Im xs e.1 g.1 ∧ e.2 = g.2) s ts ∧ Prim ts ∧ cl (ts.map Prod.fst) = stab ⊤ (lab hp hr tw y) := by
  obtain ⟨gs,g1,g2,g3⟩ := hall
  rw [runB,Bool.and_eq_true] at h
  obtain ⟨hd,h⟩ := h
  have hS := (K.series hp).1
  let C := labCalc hp hr K.len hS hM tw
  cases hrun : run (mulE M) (fun e y => canon tw (Sym.move e y)) y es cs with
  | none => rw [hrun] at h; cases h
  | some p =>
    obtain ⟨O',s'⟩ := p
    rw [hrun] at h
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
    obtain ⟨ts,t1,t2,t3,t4,t5⟩ := run_sound C y hd es gs cs O' s' g1 g2 hrun
    rw [g3] at t3 t5
    refine ⟨hd,fun z => (t5 z).trans ⟨fun ⟨g,_,q⟩ => ⟨g,q⟩,fun ⟨g,q⟩ => ⟨g,trivial,q⟩⟩,t4,ts,t1,t2,t3⟩

/-- Kette der Paare gegen die Rechendaten. -/
def sameTurns (mat : ℕ → ℕ → ℕ → ℕ) : List (List ℕ × ℕ × ℕ) → List (List UC × Turn) → Bool
  | [],[] => true
  | l::ls,t::ts => decide (l.1 = t.2.ns) && ((List.range 3).all (fun p => (List.range 3).all fun q => Nat.beq (mat l.2.1 p q) (t.2.B p q)) && (Nat.beq t.2.p l.2.2 && sameTurns mat ls ts))
  | _,_ => false

omit [Finite Q] in
theorem fit_all {φ : Q →* AddAut A} : ∀ (ls : List (List ℕ × ℕ × ℕ)) (ts : List (List UC × Turn)) (ps : List (pairs φ × ℕ)), sameTurns t.mat ls ts = true →
    List.Forall₂ (Fits3 t xs) ls ps → List.Forall₂ (fun t' g => Fit t.E rs xs t'.2 g) ts ps
  | [],[],_,_,h => by cases h; exact .nil
  | [],_::_,_,h,_ => by cases h
  | _::_,[],_,h,_ => by cases h
  | l::ls,t'::ts,_,h,hf => by
    cases hf with
    | @cons _ g _ ps h1 h2 =>
      simp only [sameTurns,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
      obtain ⟨a1,a2,a3,a4⟩ := h
      refine .cons ⟨by rw [← a1]; exact h1.1,fun p hp => ?_,a3.trans h1.2.2⟩ (fit_all ls ts ps a4 h2)
      rw [h1.2.1 p hp]
      simp only [Md.pr]
      exact Finset.sum_congr rfl fun q hq => by rw [a2 p hp q (Finset.mem_range.mp hq)]

/-- Tafel der Wirkungsmatrizen. -/
def actOk (t : Typ A) (y : ℕ) (N : Act) : Bool := (List.range 4).all fun k => (List.range 3).all fun i => (List.range 3).all fun j =>
  Nat.beq (N k i j) (t.act (y%16) (y/16%16) k i j)

omit [Finite Q] in
theorem act_fits' {y : ℕ} {N : Act} (hN : actOk t y N = true) : Fits t.E (t.op h (y%16) (y/16%16)) N := by
  simp only [actOk,List.all_eq_true,List.mem_range,Nat.beq_eq] at hN
  exact t.act_fits h _ _ fun k hk i hi j hj => hN k hk i hi j hj

/-- Lebendes Label: Anzahl aus den Tafeln. -/
theorem live {M : ℕ → ℕ → ℕ} (hM : Rule rs xs M) {es : List (List ℕ × ℕ)}
    (hall : ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun (t : List ℕ × ℕ) g => Im xs t.1 g.1 ∧ t.2 = g.2) es gs ∧ Prim gs ∧ cl (gs.map Prod.fst) = ⊤)
    {y : ℕ} {cs : List (Option (List ℕ))} {O : List ℕ} {s : List (List ℕ × ℕ)} (h0 : runB M t.tw es y cs O s = true) (hy : (!t.tw || !Nat.beq (y%16) 0) = true)
    {N : Act} (hN : actOk t y N = true) {D : Dat} (hD : datOk t.E.md N J 8 m UP UB D = true) (K0 : Sect) (RM RV : List ℕ)
    (h1 : subOk D.zs.length D.a K0 = true) (h2 : rawOk N J L 9 t.pm t.pn UA D.zs K0.mb RM RV = true)
    (ts : List (List UC × Turn)) (hU : ∀ t ∈ ts, Turn1 rs gs t.2.ns J t.1) (ht : turnsOk N J D K0 ts = true) (hs : sameTurns t.mat (turnsOf y s) ts = true)
    (l : List Spot) (hK : l.all (fun s => subOk D.zs.length D.a s.K && (Nat.beq s.K.k K0.k && s.K.mb == K0.mb)) = true)
    (h3 : l.all (fun s => spot (ts.map fun t => (t.2.T,t.2.p)) s.K s.y s.cs s.key s.O) = true)
    (h4 : ∀ s ∈ l, St s.K.ks.length s.K.a (s.key.map (dec s.K.ks.length (s.K.ks.length+s.K.a))) s.c)
    (h5 : coverOk K0.k (good 9 L e RM RV) (l.map fun s => (s.y,s.O,s.c)) = true) {n : ℕ} (hn : (l.map Spot.c).sum = n) :
    Entry.Ok hp K.rel h ⟨y,O,n⟩ := by
  obtain ⟨a1,a2,a3,gs',a4,a5,a6⟩ := label_run hp K.rel K hM hall h0
  have h8 := K.len
  have hlt : y < 256 := by simp only [domB,Bool.and_eq_true,Nat.blt_eq] at a1; exact a1.1
  have hne : t.tw = true → y%16 ≠ 0 := fun ht h0 => by rw [ht,h0] at hy; cases hy
  have T := tri_of hp K.rel h hne
  have B := K.baseQ hp
  obtain ⟨ps,p1,p2,p3⟩ := flag_chain hp K.rel h K.len (K.series hp).1 hlt (fun ht => chi_ex hp K.rel y (hne ht)) s gs' a4 a5 a6
  have S : Sp t.E (t.op h (y%16) (y/16%16)) N (t.phiL hp K.rel h y) rs xs gs J m UP UB D :=
    ⟨h.ok,K.frame hp h y,by omega,act_fits' h hN,K.base,by rw [h8]; exact hD⟩
  simp only [List.all_eq_true,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at hK
  have key := pair_cnt S T K.base2 B h.rm h.rn K0 RM RV h1 (by rw [h8]; exact h2) ts hU ht ps (fit_all _ _ _ hs p1) p2 l hK h3 h4 (by rw [h8]; exact h5)
  rw [p3,hn] at key
  exact ⟨a1,a2,a3,types_of_cnt B T key⟩

/-- Totes Label. -/
theorem void {M : ℕ → ℕ → ℕ} (hM : Rule rs xs M) {es : List (List ℕ × ℕ)}
    (hall : ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun (t : List ℕ × ℕ) g => Im xs t.1 g.1 ∧ t.2 = g.2) es gs ∧ Prim gs ∧ cl (gs.map Prod.fst) = ⊤)
    {CF AF : List Form} (hF : Forms rs gs 7 [4,5,6] CF AF) {y : ℕ} {cs : List (Option (List ℕ))} {O : List ℕ} {s : List (List ℕ × ℕ)}
    (h0 : runB M t.tw es y cs O s = true) (z : Cert)
    (hz : ((t.tw && Nat.beq (y%16) 0) || certOk (t.act (y%16) (y/16%16)) t.E.md J 9 L e t.pm t.pn CF AF z) = true) : Entry.Ok hp K.rel h ⟨y,O,0⟩ := by
  obtain ⟨a1,a2,a3,_⟩ := label_run hp K.rel K hM hall h0
  refine ⟨a1,a2,a3,lab_empty hp K.rel h fun f hf => ?_⟩
  have hne : t.tw = true → y%16 ≠ 0 := fun ht => adm_ne hp K.rel h ht hf
  rw [Bool.or_eq_true] at hz
  rcases hz with hz | hz
  · rw [Bool.and_eq_true,Nat.beq_eq] at hz; exact hne hz.1 hz.2
  · exact dead h.ok (K.frame hp h y) (t.act_fits h _ _ fun _ _ _ _ _ _ => rfl) K.base (tri_of hp K.rel h hne) K.base2 (K.baseQ hp) h.rm h.rn hF z
      (by rw [K.len]; exact hz) f hf

end Live

end Gruppen2048.Fifth.Sym
