module

public import Gruppen2048.FifthKern

/-! Geschachtelte Marken: Hat eine Marke einen Stabilisator mit wirksamen Gliedern ungerader Ordnung,
wird nur ihre Faser mit feineren Marken weiter unterteilt. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent Sym
open scoped Pointwise

/-- Baum der Marken: Blatt mit Tafeleintrag oder feinere Marken auf der Faser. -/
inductive Tree where
  | leaf (y : ℕ) (cs : List (Option (List ℕ))) (O : List ℕ) (K : Sect) (key : List ℕ) (c : ℕ)
  | node (y : ℕ) (cs : List (Option (List ℕ))) (O : List ℕ) (K : Sect) (l : List Tree) (c : ℕ)

def Tree.y : Tree → ℕ | leaf y _ _ _ _ _ => y | node y _ _ _ _ _ => y
def Tree.O : Tree → List ℕ | leaf _ _ O _ _ _ => O | node _ _ O _ _ _ => O
def Tree.c : Tree → ℕ | leaf _ _ _ _ _ c => c | node _ _ _ _ _ c => c

abbrev mulT (T S : List Vec) : List Vec := (Descent.comp (T,(0,0)) (S,(0,0))).1
abbrev actT (D : Sect) (T : List Vec) (m : ℕ) : ℕ := mkv D.mb (comb T (secv D m).1 (secv D m).2)

def keepsOk (K : Sect) (T : List Vec) : Bool :=
  (List.range K.ks.length).all fun i => let z := K.ks.getD i (0,0); Nat.beq (mkv K.mb (comb T z.1 z.2)) 0

/-- Die Marken über y (unterste k Bits gleich y) sind genau einmal erfasst. -/
def overOk (k y k' : ℕ) (l : List (ℕ × List ℕ × ℕ)) : Bool :=
  coverOk.apart l && (l.all (fun p => p.2.1.all fun m => Nat.beq (m % 2^k) y) &&
    (List.range (2^(k'-k))).all fun z => l.any fun p => has p.2.1 (y+2^k*z))

def Tree.ok (n a : ℕ) : ℕ → List (List Vec × ℕ) → Sect → Tree → Bool
  | 0,_,_,_ => false
  | _+1,es,D,leaf y cs O K key _ => subOk n a K && (Nat.beq K.k D.k && (K.mb == D.mb && spot es K y cs key O))
  | d+1,es,D,node y cs O K l c => match run mulT (actT D) y es cs with
    | none => false
    | some (O',s) => Nat.blt y (2^D.k) && (State.same O' O && (subOk n a K && (Nat.ble D.k K.k && (K.mb.map (· % 2^D.k) == D.mb &&
        (s.all (fun x => keepsOk K x.1) && (overOk D.k y K.k (l.map fun t => (t.y,t.O,t.c)) && (Nat.beq (l.map Tree.c).sum c && l.all (Tree.ok n a d s K))))))))

/-- Die benötigten Tafeleinträge. -/
def Tree.St : ℕ → Tree → Prop
  | 0,_ => True
  | _+1,leaf _ _ _ K key c => State.St K.ks.length K.a (key.map (dec K.ks.length (K.ks.length+K.a))) c
  | d+1,node _ _ _ _ l _ => ∀ t ∈ l, Tree.St d t

theorem mkv_mod (k : ℕ) : ∀ (l : List ℕ) (u : Vec), mkv (l.map (· % 2^k)) u = mkv l u % 2^k
  | [],u => (Nat.zero_mod _).symm
  | x::l,u => by
    have ih := mkv_mod k l (u.1 >>> 1,u.2 >>> 1)
    simp only [mkv,List.map_cons,comb] at ih ⊢
    cases u.1.testBit 0 <;> cases u.2.testBit 0 <;> simp only [cond_true,cond_false,plus] <;> simp only [ih,Nat.xor_mod_two_pow,Nat.zero_mod]

section

variable {Γ M : Type} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M] {n a : ℕ} {f : ℕ → M}

/-- Aussage zu einer Marke. -/
def Claim (G : Subgroup Γ) (μ : M →+ (ℕ → ZMod 2)) (k y : ℕ) (O : List ℕ) (c : ℕ) : Prop :=
  y < 2^k ∧ (∀ m ∈ O, m < 2^k) ∧ (∀ z : Set M, (∃ m ∈ O, lab μ m = z) ↔ ∃ g ∈ G, g • lab μ y = z) ∧ Cnt (stab G (lab μ y)) (lab μ y) c

theorem Tree.sound : ∀ (d : ℕ) (t : Tree) {μ : M →+ (ℕ → ZMod 2)} {D : Sect} (H : Marked M n a f μ D) {es : List (List Vec × ℕ)} {gs : List (Γ × ℕ)},
    Reps H.calcs es gs → Prim gs → t.ok n a d es D = true → t.St d → Claim (cl (gs.map Prod.fst)) μ D.k t.y t.O t.c
  | 0,_,_,_,_,_,_,_,_,h,_ => by simp [Tree.ok] at h
  | d+1,leaf y cs O K key c,μ,D,H,es,gs,hr,hp,h,hS => by
    simp only [Tree.ok,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    have HS : Marked M n a f μ K := ⟨H.model,subF h1,by rw [h3]; exact H.mark⟩
    have h5 := HS.spot_cnt hr hp h4 hS
    rw [h2] at h5
    refine ⟨?_,h5⟩
    unfold spot at h4
    split at h4
    · cases h4
    · simp only [Bool.and_eq_true,Nat.blt_eq] at h4; rw [← h2]; exact h4.1
  | d+1,node y cs O K l c,μ,D,H,es,gs,hr,hp,h,hS => by
    simp only [Tree.ok] at h
    split at h
    · cases h
    rename_i O' s hq
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq,beq_iff_eq,List.all_eq_true] at h
    obtain ⟨hy,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
    obtain rfl := State.same_eq h1
    obtain ⟨ts,t1,t2,t3,t4,t5⟩ := run_sound H.calcs y hy es gs cs O' s hr hp hq
    refine ⟨hy,t4,t5,?_⟩
    obtain ⟨ρ,hρ⟩ := model_hom H.model fun j => mbit (K.mb.getD j 0)
    have HK : Marked M n a f ρ K := ⟨H.model,subF h2,hρ⟩
    have hr' : Reps HK.calcs s ts := by
      have key : ∀ (s : List (List Vec × ℕ)) (ts : List (Γ × ℕ)), Reps H.calcs s ts → (∀ x ∈ s, keepsOk K x.1 = true) → Reps HK.calcs s ts := by
        intro s ts hr
        induction hr with
        | nil => exact fun _ => .nil
        | @cons a b l l' h _ ih =>
          intro hs
          refine .cons ⟨⟨h.1.1,keeps_of HK h.1.1 ?_⟩,h.2⟩ (ih fun x hx => hs x (List.mem_cons_of_mem _ hx))
          have := hs a List.mem_cons_self
          simpa only [keepsOk,List.all_eq_true,List.mem_range,Nat.beq_eq] using this
      exact key s ts t1 h5
    simp only [overOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true,Nat.beq_eq] at h6
    obtain ⟨b1,b2,b3⟩ := h6
    have key := HK.count hr' (fun m => Nat.beq (m % 2^D.k) y) (l.map fun t => (t.y,t.O,t.c)) (by
      simp only [coverOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,Nat.beq_eq]
      refine ⟨b1,b2,fun m hm => ?_⟩
      by_cases hmy : m % 2^D.k = y
      · right
        have e : y + 2^D.k*(m/2^D.k) = m := by rw [← hmy]; exact Nat.mod_add_div _ _
        have := b3 (m/2^D.k) (Nat.div_lt_of_lt_mul (by rw [← pow_add,Nat.add_sub_cancel' h3]; exact hm))
        rwa [e] at this
      · left; rw [← Bool.not_eq_true,Nat.beq_eq]; exact hmy) (by
      intro p hp'
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp'
      exact Tree.sound d t HK hr' t2 (h8 t ht) (hS t ht))
    rw [List.map_map] at key
    rw [t3] at key
    have e1 : (l.map ((fun p : ℕ × List ℕ × ℕ => p.2.2) ∘ fun t : Tree => (t.y,t.O,t.c))).sum = c := h7
    rw [e1] at key
    refine Eq.mp (congrArg (fun S => Cnt (stab (cl (gs.map Prod.fst)) (lab μ y)) S c) ?_) key
    ext x
    obtain ⟨u,rfl⟩ := H.model.surj x
    have e2 : mkv D.mb u = mkv K.mb u % 2^D.k := by rw [← h4]; exact mkv_mod _ _ _
    change _ ↔ μ _ = mbit y
    rw [H.val]
    constructor
    · rintro ⟨m,hm,h9,h10⟩
      rw [HK.val] at h10
      have := mbit_inj (HK.lt u) hm h10
      rw [e2,this,Nat.beq_eq.mp h9]
    · intro h9
      exact ⟨mkv K.mb u,HK.lt u,by rw [Nat.beq_eq,← e2]; exact mbit_inj (H.lt u) hy h9,HK.val u⟩

end

end Gruppen2048.Fifth.State

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State
open scoped Pointwise

section

variable {Q A : Type} [Group Q] [AddCommGroup A] {E : Md A} {O : Op A} {N : Act} {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs : List ℕ} {J m : ℕ} {UP UB : List UC} {D : Dat} {μ ν : A →+ ZMod 2}

/-- Hauptsatz je Paar mit geschachtelten Marken. -/
theorem pair_tree (S : Sp E O N φ rs xs gs J m UP UB D) (T : Tri φ μ ν) {c L e pm pn : ℕ} {us : List ℕ} {UA : List UC}
    (H : Base2 rs gs J c us L e UA)
    (B : Base Q (PC.word xs (2^c)) {x | ∃ u ∈ c::us, x = PC.word xs (2^u)} {x | x ∈ xs})
    (hpm : Reads E μ pm) (hpn : Reads E ν pn) (K : Sect) (RM RV : List ℕ) (h1 : subOk D.zs.length D.a K = true)
    (h2 : rawOk N J L (rs.length+1) pm pn UA D.zs K.mb RM RV = true)
    (ts : List (List UC × Turn)) (hU : ∀ t ∈ ts, Turn1 rs gs t.2.ns J t.1) (ht : turnsOk N J D K ts = true)
    (ps : List (pairs φ × ℕ)) (hps : List.Forall₂ (fun t g => Fit E rs xs t.2 g) ts ps) (hp : Prim ps)
    (d : ℕ) (l : List Tree) (h3 : l.all (Tree.ok D.zs.length D.a d (ts.map fun t => (t.2.T,t.2.p)) K) = true) (h4 : ∀ t ∈ l, Tree.St d t)
    (h5 : coverOk K.k (good (rs.length+1) L e RM RV) (l.map fun s => (s.y,s.O,s.c)) = true) :
    Cnt (cl (ps.map Prod.fst)) {x : Classes φ | AdmC μ ν x} (l.map Tree.c).sum := by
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
    exact Tree.sound d s HM hr hp (List.all_eq_true.mp h3 s hs) (h4 s hs))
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

end

open Fifth.Full LastPair ThirdSingle Chain

section

variable {Q : Type} [Group Q] [Finite Q] {A : Type} [AddCommGroup A] {rs : Code} {xs : List Q} {gs : List ℕ} {J m L e : ℕ} {UP UB UA : List UC} {w1 : List (List ℕ)} {w2 : ℕ × ℕ}
variable (hp : PC.Presents rs xs) {t : Typ A} (h : t.Good) (K : Core rs gs J m UP UB L e UA w1 w2)

/-- Lebendes Label mit geschachtelten Marken: Anzahl aus den Tafeln. -/
theorem live_tree {M : ℕ → ℕ → ℕ} (hM : Rule rs xs M) {es : List (List ℕ × ℕ)}
    (hall : ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun (t : List ℕ × ℕ) g => Im xs t.1 g.1 ∧ t.2 = g.2) es gs ∧ Prim gs ∧ cl (gs.map Prod.fst) = ⊤)
    {y : ℕ} {cs : List (Option (List ℕ))} {O : List ℕ} {s : List (List ℕ × ℕ)} (h0 : runB M t.tw es y cs O s = true) (hy : (!t.tw || !Nat.beq (y%16) 0) = true)
    {N : Act} (hN : actOk t y N = true) {D : Dat} (hD : datOk t.E.md N J 8 m UP UB D = true) (K0 : Sect) (RM RV : List ℕ)
    (h1 : subOk D.zs.length D.a K0 = true) (h2 : rawOk N J L 9 t.pm t.pn UA D.zs K0.mb RM RV = true)
    (ts : List (List UC × Turn)) (hU : ∀ t ∈ ts, Turn1 rs gs t.2.ns J t.1) (ht : turnsOk N J D K0 ts = true) (hs : sameTurns t.mat (turnsOf y s) ts = true)
    (d : ℕ) (l : List Tree) (h3 : l.all (Tree.ok D.zs.length D.a d (ts.map fun t => (t.2.T,t.2.p)) K0) = true) (h4 : ∀ t ∈ l, Tree.St d t)
    (h5 : coverOk K0.k (good 9 L e RM RV) (l.map fun s => (s.y,s.O,s.c)) = true) {n : ℕ} (hn : (l.map Tree.c).sum = n) :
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
  have key := pair_tree S T K.base2 B h.rm h.rn K0 RM RV h1 (by rw [h8]; exact h2) ts hU ht ps (fit_all _ _ _ hs p1) p2 d l h3 h4 (by rw [h8]; exact h5)
  rw [p3,hn] at key
  exact ⟨a1,a2,a3,types_of_cnt B T key⟩

end

end Gruppen2048.Fifth.Sym
