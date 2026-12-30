module

public import Gruppen2048.FifthFlag
public import Gruppen2048.FifthSub

/-! Zulässigkeit als Rechnung: Quadrate und Kommutatoren mit P₁ als Formen, Bedingung an die Markenbits. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State
open scoped commutatorElement

variable {Q A : Type} [Group Q] [AddCommGroup A] {O : Op A} {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs : List ℕ} {J : ℕ}
  {μ ν : A →+ ZMod 2}

def gn (n : ℕ) : Pt := (((0,0),0),n)

/-- Probe (u,q): q = 0 Quadrat von x_u, q = i+1 Kommutator [x_i,x_u]; das Bit sagt, ob der Wert in Q gleich x_c statt 1 ist. -/
def ask (rs : Code) (gs : List ℕ) (c u q : ℕ) : Bool × (Pt × Pt) :=
  let f := smul (withTails one rs gs 0)
  let l := bif Nat.beq q 0 then f (gn (2^u)) (gn (2^u)) else f (gn (2^(q-1))) (gn (2^u))
  let r := bif Nat.beq q 0 then gn 0 else f (gn (2^u)) (gn (2^(q-1)))
  bif Nat.beq l.2 r.2 then (false,(l,r)) else (true,(l,f (gn (2^c)) r))

def asks (rs : Code) (gs : List ℕ) (c : ℕ) (us : List ℕ) : List (Bool × (Pt × Pt)) :=
  us.flatMap fun u => (List.range (rs.length+1)).map (ask rs gs c u)

theorem ask_val (F : Frame O φ rs xs gs J) (f : cocycles φ) {c u q : ℕ} (hc : c < rs.length) (hu : u < rs.length) (hq : q ≤ rs.length)
    (hs : Same (ask rs gs c u q).2 = true) :
    (if q = 0 then (sec f (PC.word xs (2^u)))^2 else ⁅sec f (PC.word xs (2^(q-1))),sec f (PC.word xs (2^u))⁆) =
      incHom f (.ofAdd (ev O J (tl rs xs f) (diff (ask rs gs c u q).2))) * (if (ask rs gs c u q).1 then sec f (PC.word xs (2^c)) else 1) := by
  have hl := Relations.length F.pres.rels
  have hm := smul_val (O := O) (ι := incHom f) F.small _ _ (F.trel f)
  have hg (i : ℕ) (hi : i < rs.length) : val O J (tl rs xs f) (incHom f) (xs.map (sec f)) (gn (2^i)) = sec f (PC.word xs (2^i)) := by
    simp only [gn,val,ev_zero,ofAdd_zero,map_one,one_mul]
    rw [PC.word_single _ i (by simpa [hl] using hi),PC.word_single xs i (hl ▸ hi),List.getElem_map]
  have hone : val O J (tl rs xs f) (incHom f) (xs.map (sec f)) (gn 0) = 1 := by
    simp [gn,val,ev_zero,PC.word_zero]
  have h := diff_val (O := O) (J := J) (t := tl rs xs f) (ι := incHom f) (xs.map (sec f)) _ hs
  rw [← h]
  clear h
  by_cases h0 : q = 0
  · subst h0
    simp only [ask,show Nat.beq 0 0 = true from rfl,cond_true,ite_true]
    cases Nat.beq _ _ <;> simp only [cond_true,cond_false,hm,hg u hu,hg c hc,hone,ite_true] <;> simp [pow_two]
  · have hb : Nat.beq q 0 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact h0
    have hi : q-1 < rs.length := by omega
    simp only [ask,hb,cond_false,h0,ite_false]
    cases Nat.beq _ _ <;> simp only [cond_true,cond_false,hm,hg u hu,hg c hc,hg _ hi,ite_true] <;>
      simp [commutatorElement_def,mul_assoc]

/-- Bedingung an die Bits: m die μ-Werte, v die ν-Werte, e die Exponenten von x_c; die ersten w Proben gehören zu x_c. -/
def goodRaw (w N : ℕ) (e m v : ℕ) : Bool :=
  Nat.beq (m % 2^w) 0 && (!Nat.beq (v % 2^w) 0 && (!Nat.beq (m % 2^N) 0 && !Nat.beq (m % 2^N) (e % 2^N)))

theorem low_ne (x y N : ℕ) : (!Nat.beq (x % 2^N) (y % 2^N)) = true ↔ ∃ k < N, x.testBit k ≠ y.testBit k := by
  rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    refine h (Nat.eq_of_testBit_eq fun k => ?_)
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hk : k < N
    · rw [hn k hk]
    · simp [hk]
  · rintro ⟨k,hk,h⟩ he
    have := congrArg (fun z => z.testBit k) he
    simp only [Nat.testBit_mod_two_pow,hk,decide_true,Bool.true_and] at this
    exact h this

theorem adm_asks (F : Frame O φ rs xs gs J) (T : Tri φ μ ν) {c : ℕ} {us : List ℕ} (hus : ∀ u ∈ c::us, u < rs.length)
    (B : Base Q (PC.word xs (2^c)) {x | ∃ u ∈ c::us, x = PC.word xs (2^u)} {x | x ∈ xs}) (f : cocycles φ)
    (hs : (asks rs gs c (c::us)).all (fun p => Same p.2) = true)
    (h0 : (List.range (rs.length+1)).all (fun q => !(ask rs gs c c q).1) = true) (e m v : ℕ)
    (hm : ∀ k (h : k < (asks rs gs c (c::us)).length), (m.testBit k = true ↔ μ (ev O J (tl rs xs f) (diff (asks rs gs c (c::us))[k].2)) ≠ 0))
    (hv : ∀ k (h : k < (asks rs gs c (c::us)).length), k < rs.length+1 → (v.testBit k = true ↔ ν (ev O J (tl rs xs f) (diff (asks rs gs c (c::us))[k].2)) ≠ 0))
    (he : ∀ k (h : k < (asks rs gs c (c::us)).length), e.testBit k = (asks rs gs c (c::us))[k].1) :
    Adm f μ ν ↔ goodRaw (rs.length+1) (asks rs gs c (c::us)).length e m v = true := by
  have hl := Relations.length F.pres.rels
  set As := asks rs gs c (c::us) with hAs
  let d (u q : ℕ) : A := ev O J (tl rs xs f) (diff (ask rs gs c u q).2)
  have hc := hus c List.mem_cons_self
  -- Proben zu x_c stehen vorn
  have hfront (q : ℕ) (hq : q < rs.length+1) : ∃ h : q < As.length, As[q] = ask rs gs c c q := by
    have e1 : As = (List.range (rs.length+1)).map (ask rs gs c c) ++ us.flatMap fun u => (List.range (rs.length+1)).map (ask rs gs c u) := by
      rw [hAs,asks,List.flatMap_cons]
    have h1 : q < As.length := by rw [e1,List.length_append,List.length_map,List.length_range]; omega
    refine ⟨h1,?_⟩
    simp only [e1]
    rw [List.getElem_append_left (by simpa using hq)]; simp
  have hmem (u q : ℕ) (hu : u ∈ c::us) (hq : q ≤ rs.length) : ask rs gs c u q ∈ As :=
    List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨q,List.mem_range.mpr (Nat.lt_succ_of_le hq),rfl⟩⟩
  have hform (k : ℕ) (h : k < As.length) : ∃ u ∈ c::us, ∃ q ≤ rs.length, As[k] = ask rs gs c u q := by
    obtain ⟨u,hu,h1⟩ := List.mem_flatMap.mp (List.getElem_mem h)
    obtain ⟨q,hq,h2⟩ := List.mem_map.mp h1
    exact ⟨u,hu,q,Nat.le_of_lt_succ (List.mem_range.mp hq),h2.symm⟩
  have hsame (u q : ℕ) (hu : u ∈ c::us) (hq : q ≤ rs.length) : Same (ask rs gs c u q).2 = true :=
    List.all_eq_true.mp hs _ (hmem u q hu hq)
  have hflag (q : ℕ) (hq : q ≤ rs.length) : (ask rs gs c c q).1 = false := by
    have := List.all_eq_true.mp h0 q (List.mem_range.mpr (Nat.lt_succ_of_le hq))
    simpa using this
  have val0 (u : ℕ) (hu : u ∈ c::us) := ask_val F f hc (hus u hu) (Nat.zero_le _) (hsame u 0 hu (Nat.zero_le _))
  have valq (u i : ℕ) (hu : u ∈ c::us) (hi : i < rs.length) := ask_val F f (q := i+1) hc (hus u hu) hi (hsame u (i+1) hu hi)
  simp only [ite_true] at val0
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at valq
  have hcc : f.val (PC.word xs (2^c)) (PC.word xs (2^c)) = d c 0 := by
    have h1 := val0 c List.mem_cons_self
    rw [hflag 0 (Nat.zero_le _)] at h1
    have h2 := congrArg Ext.a h1
    simp only [Bool.false_eq_true,ite_false,mul_one] at h2
    rw [pow_two,Ext.sec_mul,B.sq] at h2
    rw [show (sec f (1 : Q)) = 1 from rfl,mul_one] at h2
    exact h2
  have hcx (i : ℕ) (hi : i < rs.length) : ⁅sec f (PC.word xs (2^i)),sec f (PC.word xs (2^c))⁆ = incHom f (.ofAdd (d c (i+1))) := by
    have h1 := valq c i List.mem_cons_self hi
    rw [hflag (i+1) hi] at h1
    simpa using h1
  have hxs (P : Q → Prop) : (∀ x ∈ {x | x ∈ xs}, P x) ↔ ∀ i < rs.length, P (PC.word xs (2^i)) := by
    constructor
    · intro h i hi; exact h _ (by change _ ∈ xs; rw [PC.word_single xs i (hl ▸ hi)]; exact List.getElem_mem _)
    · intro h x hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (show x ∈ xs from hx)
      rw [← PC.word_single xs i hi]; exact h i (hl ▸ hi)
  have wallq (h1 : μ (f.val (PC.word xs (2^c)) (PC.word xs (2^c))) = 0) (w : ZMod 2) (a : A) (b : Bool) :
      incHom f (.ofAdd a) * (if b then sec f (PC.word xs (2^c)) else 1) ∈ wall T B f h1 w ↔ μ a = if b then w else 0 := by
    change ((_ * _ : Ext f).x = 1 ∧ _) ∨ ((_ * _ : Ext f).x = _ ∧ _) ↔ _
    cases b
    · simp only [Bool.false_eq_true,ite_false,mul_one]
      constructor
      · rintro (h | h)
        · exact h.2
        · exact absurd h.1.symm B.ne
      · intro h; exact .inl ⟨by first | rfl | trivial,h⟩
    · have hx : (incHom f (.ofAdd a) * sec f (PC.word xs (2^c)) : Ext f) = ⟨a,PC.word xs (2^c)⟩ := inc_sec _ _
      simp only [ite_true,hx]
      constructor
      · rintro (h | h)
        · exact absurd h.1 B.ne
        · exact h.2
      · intro h; exact .inr ⟨by first | rfl | trivial,h⟩
  -- Umformung in Aussagen über d
  have key : Adm f μ ν ↔ (∀ q ≤ rs.length, μ (d c q) = 0) ∧ (∃ q ≤ rs.length, ν (d c q) ≠ 0) ∧
      ∀ w : ZMod 2, ∃ u ∈ c::us, ∃ q ≤ rs.length, μ (d u q) ≠ if (ask rs gs c u q).1 then w else 0 := by
    rw [adm_iff T B f]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      have h2' : ∀ i < rs.length, μ (d c (i+1)) = 0 := fun i hi => by
        have := (hxs _).mp h2 i hi; rwa [hcx i hi,inc_third] at this
      refine ⟨fun q hq => ?_,?_,fun w => ?_⟩
      · cases q with
        | zero => rw [← hcc]; exact h1
        | succ i => exact h2' i hq
      · rcases h3 with h3 | ⟨x,hx,h3⟩
        · exact ⟨0,Nat.zero_le _,by rwa [← hcc]⟩
        · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (show x ∈ xs from hx)
          have hi' : i < rs.length := hl ▸ hi
          rw [← PC.word_single xs i hi,hcx i hi',inc_fourth] at h3
          exact ⟨i+1,hi',fun h => h3 ⟨h2' i hi',h⟩⟩
      · by_contra hn
        push Not at hn
        refine h4 w ?_
        rintro _ ⟨u,hu,rfl⟩
        refine ⟨?_,(hxs _).mpr fun i hi => ?_⟩
        · rw [val0 u hu,wallq h1]; exact hn u hu 0 (Nat.zero_le _)
        · rw [valq u i hu hi,wallq h1]; exact hn u hu (i+1) hi
    · rintro ⟨h1,h2,h3⟩
      have h1' : μ (f.val (PC.word xs (2^c)) (PC.word xs (2^c))) = 0 := by rw [hcc]; exact h1 0 (Nat.zero_le _)
      refine ⟨h1',(hxs _).mpr fun i hi => ?_,?_,fun w hn => ?_⟩
      · rw [hcx i hi,inc_third]; exact h1 (i+1) hi
      · obtain ⟨q,hq,h⟩ := h2
        cases q with
        | zero => left; rwa [hcc]
        | succ i =>
          right
          refine ⟨PC.word xs (2^i),?_,?_⟩
          · change _ ∈ xs; rw [PC.word_single xs i (hl ▸ hq)]; exact List.getElem_mem _
          · rw [hcx i hq,inc_fourth]; exact fun hh => h hh.2
      · obtain ⟨u,hu,q,hq,h⟩ := h3 w
        obtain ⟨h4,h5⟩ := hn _ ⟨u,hu,rfl⟩
        cases q with
        | zero => rw [val0 u hu,wallq h1'] at h4; exact h h4
        | succ i =>
          have := (hxs _).mp h5 i hq
          rw [valq u i hu hq,wallq h1'] at this; exact h this
  rw [key]
  have z2 : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide
  simp only [goodRaw,Bool.and_eq_true,low_ne m 0 As.length |> (by simpa using ·),low_ne m e As.length]
  have hzero (x N : ℕ) : (!Nat.beq (x % 2^N) 0) = true ↔ ∃ k < N, x.testBit k = true := by
    have := low_ne x 0 N; simpa using this
  have hzero' (x N : ℕ) : Nat.beq (x % 2^N) 0 = true ↔ ∀ k < N, x.testBit k = false := by
    have := hzero x N
    cases hb : Nat.beq (x % 2^N) 0
    · rw [hb] at this
      simp only [Bool.false_eq_true,false_iff,not_forall]
      obtain ⟨k,hk,h⟩ := this.mp rfl
      exact ⟨k,hk,by simp [h]⟩
    · rw [hb] at this
      simp only [true_iff]
      intro k hk
      by_contra hn
      exact absurd (this.mpr ⟨k,hk,by simpa using hn⟩) (by decide)
  rw [hzero',hzero,hzero]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h k hk
      obtain ⟨h1,h2⟩ := hfront k hk
      by_contra hn
      have := (hm k h1).mp (by simpa using hn)
      rw [h2] at this; exact this (h k (Nat.le_of_lt_succ hk))
    · intro h q hq
      obtain ⟨h1,h2⟩ := hfront q (Nat.lt_succ_of_le hq)
      by_contra hn
      have := (hm q h1).mpr (by rw [h2]; exact hn)
      rw [h q (Nat.lt_succ_of_le hq)] at this; cases this
  · constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨h1,h2⟩ := hfront q (Nat.lt_succ_of_le hq)
      exact ⟨q,Nat.lt_succ_of_le hq,(hv q h1 (Nat.lt_succ_of_le hq)).mpr (by rw [h2]; exact h)⟩
    · rintro ⟨q,hq,h⟩
      obtain ⟨h1,h2⟩ := hfront q hq
      have := (hv q h1 hq).mp h
      rw [h2] at this; exact ⟨q,Nat.le_of_lt_succ hq,this⟩
  · have ex (w : ZMod 2) : (∃ u ∈ c::us, ∃ q ≤ rs.length, μ (d u q) ≠ if (ask rs gs c u q).1 then w else 0) ↔
        ∃ k, ∃ h : k < As.length, μ (ev O J (tl rs xs f) (diff As[k].2)) ≠ if As[k].1 then w else 0 := by
      constructor
      · rintro ⟨u,hu,q,hq,h⟩
        obtain ⟨k,hk,h1⟩ := List.getElem_of_mem (hmem u q hu hq)
        exact ⟨k,hk,by rw [h1]; exact h⟩
      · rintro ⟨k,hk,h⟩
        obtain ⟨u,hu,q,hq,h1⟩ := hform k hk
        rw [h1] at h; exact ⟨u,hu,q,hq,h⟩
    have a0 : (∃ k, ∃ h : k < As.length, μ (ev O J (tl rs xs f) (diff As[k].2)) ≠ if As[k].1 then (0 : ZMod 2) else 0) ↔
        ∃ k < As.length, m.testBit k = true := by
      constructor
      · rintro ⟨k,hk,h⟩; exact ⟨k,hk,(hm k hk).mpr (by simpa using h)⟩
      · rintro ⟨k,hk,h⟩; exact ⟨k,hk,by simpa using (hm k hk).mp h⟩
    have a1 : (∃ k, ∃ h : k < As.length, μ (ev O J (tl rs xs f) (diff As[k].2)) ≠ if As[k].1 then (1 : ZMod 2) else 0) ↔
        ∃ k < As.length, m.testBit k ≠ e.testBit k := by
      have b (k : ℕ) (hk : k < As.length) : (μ (ev O J (tl rs xs f) (diff As[k].2)) ≠ if As[k].1 then (1 : ZMod 2) else 0) ↔ m.testBit k ≠ e.testBit k := by
        have h1 := hm k hk
        rw [he k hk]
        revert h1
        generalize μ (ev O J (tl rs xs f) (diff As[k].2)) = y
        generalize m.testBit k = p
        generalize As[k].1 = r
        revert y p r; decide
      constructor
      · rintro ⟨k,hk,h⟩; exact ⟨k,hk,(b k hk).mp h⟩
      · rintro ⟨k,hk,h⟩; exact ⟨k,hk,(b k hk).mpr h⟩
    constructor
    · intro h; exact ⟨a0.mp ((ex 0).mp (h 0)),a1.mp ((ex 1).mp (h 1))⟩
    · rintro ⟨h1,h2⟩ w
      have : w = 0 ∨ w = 1 := by revert w; decide
      rcases this with rfl | rfl
      · exact (ex 0).mpr (a0.mpr h1)
      · exact (ex 1).mpr (a1.mpr h2)

end Gruppen2048.Fifth.Sym
