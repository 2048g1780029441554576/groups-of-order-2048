module

public import Gruppen2048.FifthSpace

/-! Das Rechenmodell von H²(Q,K) und die Matrizen der verträglichen Paare darauf. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Ext Descent

variable {Q : Type} [Group Q] {φ : Q →* AddAut K} {rs : Code} {xs : List Q} {gs : List (Bool × Bool)} {J : ℕ}

theorem emb_mem (N : ℕ) (v : ℕ → K) : emb N v ∈ span (evens N ((List.range (N+N)).map fun j => (2^j,0))) := by
  have := even_mem N ((List.range (N+N)).map fun j => ((2^j,0) : Vec)) (by simp) v
  rwa [lin_id] at this

theorem span_append (l m : List Vec) : span (l++m) = span l ⊔ span m := by
  rw [span,span,span,← AddSubgroup.closure_union]
  congr 1; ext y
  simp only [List.mem_append,Set.mem_setOf_eq,Set.mem_union,or_and_right,exists_or]

/-- Rechendaten eines Moduls H²: Basisvektoren zs, davon a der Ordnung vier, Randzeilen bs,
Gleichungszeilen ps. -/
structure Space (φ : Q →* AddAut K) (rs : Code) (xs : List Q) (gs : List (Bool × Bool)) (J : ℕ)
    (zs bs ps : List Vec) (a mb mp : ℕ) (cs : List Vec) : Prop where
  frame : Frame φ rs xs gs J
  reals : ∀ z ∈ zs, ∃ f : cocycles φ, Normal rs.length xs f ∧ TL rs xs J φ f = row z
  edges : (Fifth.edges φ).map (TL rs xs J φ) = span (evens rs.length bs)
  kills : ∀ f : cocycles φ, lin ps (TL rs xs J φ f) = 0
  width : ps.length = J+J
  wide : bs.length = rs.length+rs.length
  oB : Nat.card (span (evens rs.length bs)) = 2^mb
  oS : Nat.card (span (zs ++ evens rs.length bs)) = 2^(mb+(zs.length+a))
  oW : Nat.card (span (evens J ((List.range (J+J)).map fun j => (2^j,0)))) = 2^(mp+(mb+(zs.length+a)))
  oP : Nat.card (span (evens J ps)) = 2^mp
  le : a ≤ zs.length
  even : ∀ j < zs.length, a ≤ j → Fits rs.length (cs.getD j (0,0)) = true ∧
    row (twice (zs.getD j (0,0))) = row (comb bs (cs.getD j (0,0)).1 (cs.getD j (0,0)).2)

variable {zs bs ps cs : List Vec} {a mb mp : ℕ}

theorem Space.comb_mem (S : Space φ rs xs gs J zs bs ps a mb mp cs) (c : Vec) (hc : Fits rs.length c = true) :
    row (comb bs c.1 c.2) ∈ span (evens rs.length bs) := by
  rw [row_comb,← emb_unp rs.length (c.1,c.2) hc]
  exact even_mem _ _ S.wide _

/-- Alle Relatorwerte: das Erzeugnis von zs und den Rändern. -/
theorem Space.range (S : Space φ rs xs gs J zs bs ps a mb mp cs) :
    (TL rs xs J φ).range = span (zs ++ evens rs.length bs) := by
  set W := span (evens J ((List.range (J+J)).map fun j => (2^j,0)))
  have hW : Nat.card (W.map (linHom ps)) * Nat.card (W ⊓ (linHom ps).ker : AddSubgroup Seq) = Nat.card W := by
    have h := card_range_mul ((linHom ps).comp W.subtype)
    have h1 : ((linHom ps).comp W.subtype).range = W.map (linHom ps) := by
      rw [AddMonoidHom.range_eq_map,← AddSubgroup.map_map,← AddMonoidHom.range_eq_map,AddSubgroup.range_subtype]
    have h2 : Nat.card ((linHom ps).comp W.subtype).ker = Nat.card (W ⊓ (linHom ps).ker : AddSubgroup Seq) :=
      Nat.card_congr ⟨fun s => ⟨s.1.1,s.1.2,s.2⟩,fun s => ⟨⟨s.1,s.2.1⟩,s.2.2⟩,fun _ => rfl,fun _ => rfl⟩
    rwa [h1,h2] at h
  rw [lin_evens J ps S.width,S.oP,S.oW,pow_add] at hW
  have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos mp) hW
  have hle1 : (TL rs xs J φ).range ≤ W ⊓ (linHom ps).ker := by
    rintro _ ⟨f,rfl⟩; exact ⟨emb_mem J _,S.kills f⟩
  have hle2 : span (zs ++ evens rs.length bs) ≤ (TL rs xs J φ).range := by
    rw [span_append]
    refine sup_le ((AddSubgroup.closure_le _).mpr ?_) ?_
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨f,-,hf⟩ := S.reals z hz
      exact ⟨f,hf⟩
    · rw [← S.edges]; rintro _ ⟨f,-,rfl⟩; exact ⟨f,rfl⟩
  have : Finite (W ⊓ (linHom ps).ker : AddSubgroup Seq) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact (Nat.two_pow_pos _).ne')
  have h := AddSubgroup.eq_of_le_of_card_ge (hle2.trans hle1) (by rw [hc,S.oS])
  exact le_antisymm (h ▸ hle1) hle2

instance [Finite Q] : Finite (cocycles φ) := Finite.of_injective (fun f => f.val) Subtype.val_injective

theorem Space.card (S : Space φ rs xs gs J zs bs ps a mb mp cs) [Finite Q] :
    Nat.card (Classes φ) = 2^(zs.length+a) := by
  have h1 := card_range_mul (TL rs xs J φ)
  have h2 := card_map_mul (TL rs xs J φ) (Fifth.edges φ) (TL_ker S.frame)
  have h3 := (Fifth.edges φ).card_mul_index
  rw [AddSubgroup.index_eq_card] at h3
  rw [S.range,S.oS] at h1
  rw [S.edges,S.oB] at h2
  rw [← h1,← h2,pow_add] at h3
  have hk : 0 < Nat.card (TL rs xs J φ).ker := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.two_pow_pos mb) hk)
  rw [h3]; ring

/-- Klassen mit gleichen Relatorwerten bis auf Ränder. -/
theorem Space.class_eq (S : Space φ rs xs gs J zs bs ps a mb mp cs) {f g : cocycles φ}
    (h : TL rs xs J φ f - TL rs xs J φ g ∈ span (evens rs.length bs)) :
    (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk g := by
  rw [← S.edges,← map_sub] at h
  obtain ⟨b,hb,he⟩ := h
  have h1 : (f - g) - b ∈ Fifth.edges φ := TL_ker S.frame (by
    rw [AddMonoidHom.mem_ker,map_sub,he,sub_self])
  have h2 := add_mem h1 hb
  rw [sub_add_cancel] at h2
  rw [eq_comm,QuotientAddGroup.eq,neg_add_eq_sub]; exact h2

theorem four_class (x : Classes φ) : 4 • x = 0 := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  have : 4 • f = 0 := by
    apply Subtype.ext; funext x y
    have h : ∀ a : K, 4 • a = 0 := by decide
    exact h _
  change QuotientAddGroup.mk (4 • f) = _
  rw [this]; rfl

theorem four_seq (x : Seq) : 4 • x = 0 := by
  funext i
  have h : ∀ a : ZMod 4, 4 • a = 0 := by decide
  exact h _

variable (φ rs xs J zs) in
/-- Basiskozykel: normal mit Relatorwerten zs. -/
def Basis (c : ℕ → cocycles φ) : Prop :=
  ∀ j < zs.length, Normal rs.length xs (c j) ∧ TL rs xs J φ (c j) = row (zs.getD j (0,0))

theorem Space.basis (S : Space φ rs xs gs J zs bs ps a mb mp cs) : ∃ c, Basis φ rs xs J zs c := by
  have h : ∀ j, ∃ f : cocycles φ, j < zs.length → Normal rs.length xs f ∧ TL rs xs J φ f = row (zs.getD j (0,0)) := by
    intro j
    by_cases hj : j < zs.length
    · obtain ⟨f,hf⟩ := S.reals zs[j] (List.getElem_mem hj)
      exact ⟨f,fun _ => by simpa [List.getD_eq_getElem?_getD,hj] using hf⟩
    · exact ⟨0,fun h => absurd h hj⟩
  choose c hc using h
  exact ⟨c,hc⟩

/-- Relatorwerte einer Linearkombination. -/
theorem Basis.value {c : ℕ → cocycles φ} (hc : Basis φ rs xs J zs c) (u : Vec) :
    TL rs xs J φ (∑ j ∈ Finset.range zs.length, (row u j).val • c j) = row (comb zs u.1 u.2) := by
  rw [map_sum,row_comb]
  funext i
  rw [Finset.sum_apply,lin]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_nsmul,(hc j (Finset.mem_range.mp hj)).2,Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem class_val (c : ℕ → cocycles φ) (n : ℕ) (u : Vec) :
    valM n (fun j => (QuotientAddGroup.mk (c j) : Classes φ)) u =
      QuotientAddGroup.mk (∑ j ∈ Finset.range n, (row u j).val • c j) := by
  change _ = QuotientAddGroup.mk' (Fifth.edges φ) _
  rw [map_sum,valM]
  exact Finset.sum_congr rfl fun j _ => (map_nsmul (QuotientAddGroup.mk' (Fifth.edges φ)) _ _).symm

theorem Space.model [Finite Q] (S : Space φ rs xs gs J zs bs ps a mb mp cs) {c : ℕ → cocycles φ}
    (hc : Basis φ rs xs J zs c) : Model (Classes φ) zs.length a (fun j => QuotientAddGroup.mk (c j)) := by
  set f : ℕ → Classes φ := fun j => QuotientAddGroup.mk (c j)
  have htwo : ∀ j < zs.length, a ≤ j → f j + f j = 0 := by
    intro j hj ha
    have h := S.class_eq (f := c j + c j) (g := 0) (by
      rw [map_zero,sub_zero,map_add,(hc j hj).2,← row_twice,(S.even j hj ha).2]
      exact S.comb_mem _ (S.even j hj ha).1)
    exact h
  have hsurj : ∀ x : Classes φ, ∃ u : Vec, valM zs.length f u = x := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk_surjective x
    have hg : TL rs xs J φ g ∈ span (zs ++ evens rs.length bs) := by rw [← S.range]; exact ⟨g,rfl⟩
    rw [span_append] at hg
    obtain ⟨y,hy,b,hb,he⟩ := AddSubgroup.mem_sup.mp hg
    have : ∃ u : Vec, row (comb zs u.1 u.2) = y := by
      refine AddSubgroup.closure_induction (p := fun y _ => ∃ u : Vec, row (comb zs u.1 u.2) = y) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨z,hz,rfl⟩
        obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz
        exact ⟨(2^j,0),by rw [row_comb,lin_unit zs j hj]⟩
      · exact ⟨(0,0),by rw [row_comb,row_zero]; exact (linHom zs).map_zero⟩
      · rintro _ _ - - ⟨u,rfl⟩ ⟨w,rfl⟩
        exact ⟨plus u w,by rw [row_comb,row_comb,row_comb,Prod.mk.eta,row_plus,lin_add]⟩
      · rintro _ - ⟨u,rfl⟩
        refine ⟨plus (plus u u) u,?_⟩
        rw [row_comb,row_comb,Prod.mk.eta,row_plus,row_plus,lin_add,lin_add,eq_neg_iff_add_eq_zero]
        generalize lin zs (row u) = x
        have e : x + x + x + x = 4 • x := by
          have h (y : Seq) : (3+1) • y = y + y + y + y := by
            rw [succ_nsmul,succ_nsmul,two_nsmul]
          exact (h x).symm
        rw [e,four_seq]
    obtain ⟨u,hu⟩ := this
    refine ⟨u,?_⟩
    rw [class_val]
    refine (S.class_eq ?_).symm
    rw [hc.value,hu,← he,add_sub_cancel_left]; exact hb
  -- Werte hängen nur von den Kettenbits ab
  let cut (u : Vec) : Fin (2^zs.length) × Fin (2^a) :=
    (⟨u.1 % 2^zs.length,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,⟨u.2 % 2^a,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  let G (p : Fin (2^zs.length) × Fin (2^a)) : Classes φ := valM zs.length f (p.1.val,p.2.val)
  have hcut (u : Vec) : valM zs.length f u = G (cut u) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have h1 : (u.1 % 2^zs.length).testBit j = u.1.testBit j := by rw [Nat.testBit_mod_two_pow]; simp [hj]
    by_cases ha : j < a
    · have h2 : (u.2 % 2^a).testBit j = u.2.testBit j := by rw [Nat.testBit_mod_two_pow]; simp [ha]
      simp only [row,cut,h1,h2]
    · have h2 : (u.2 % 2^a).testBit j = false := by rw [Nat.testBit_mod_two_pow]; simp [ha]
      have h3 := htwo j hj (not_lt.mp ha)
      simp only [row,cut,h1,h2]
      cases u.1.testBit j <;> cases u.2.testBit j
      · rfl
      · change 2 • f j = 0 • f j; rw [two_nsmul,h3,zero_nsmul]
      · rfl
      · change 3 • f j = 1 • f j; rw [succ_nsmul,two_nsmul,h3,zero_add,one_nsmul]
  have hG : Function.Bijective G := by
    have hs : Function.Surjective G := fun x => by
      obtain ⟨u,hu⟩ := hsurj x; exact ⟨cut u,by rw [← hcut,hu]⟩
    refine (Nat.bijective_iff_surjective_and_card G).mpr ⟨hs,?_⟩
    rw [S.card,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_fin,pow_add]
  refine ⟨four_class,S.le,htwo,fun u w h L hL => ?_,hsurj⟩
  rw [hcut u,hcut w] at h
  have h1 := hG.1 h
  have h2 : u.1 % 2^zs.length = w.1 % 2^zs.length := congrArg (fun p => p.1.val) h1
  have h3 : u.2 % 2^a = w.2 % 2^a := congrArg (fun p => p.2.val) h1
  by_cases hn : L < zs.length
  · rw [tb_lo hn,tb_lo hn]
    have := congrArg (fun m => m.testBit L) h2
    simpa [Nat.testBit_mod_two_pow,hn] using this
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
    rw [tb_hi,tb_hi]
    have hj : j < a := by omega
    have := congrArg (fun m => m.testBit j) h3
    simpa [Nat.testBit_mod_two_pow,hj] using this

/-! ### Ausgewählte Assoziativitätsgleichungen -/

def trips (rs : Code) (gs : List (Bool × Bool)) (l : List (ℕ × ℕ × ℕ)) : List ((Form × ℕ) × (Form × ℕ)) :=
  let f := smul (withTails one rs gs 0)
  l.map fun t =>
    let a : Form × ℕ := (((0,0),0),2^t.1)
    let b : Form × ℕ := (((0,0),0),2^t.2.1)
    let c : Form × ℕ := (((0,0),0),2^t.2.2)
    (f (f a b) c,f a (f b c))

theorem trips_mem (rs : Code) (gs : List (Bool × Bool)) (l : List (ℕ × ℕ × ℕ)) {n : ℕ}
    (hl : l.all (fun t => Nat.blt t.1 n && (Nat.blt t.2.1 n && Nat.blt t.2.2 n)) = true)
    (hs : (trips rs gs l).all Same = true) :
    ∀ p ∈ trips rs gs l, p ∈ triples (smul (withTails one rs gs 0)) n ∧ Same p = true := by
  intro p hp
  refine ⟨?_,List.all_eq_true.mp hs p hp⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  have h := List.all_eq_true.mp hl t ht
  simp only [Bool.and_eq_true,Nat.blt_eq] at h
  simp only [triples,List.mem_flatMap,List.mem_map]
  exact ⟨_,⟨t.1,List.mem_range.mpr h.1,rfl⟩,_,⟨t.2.1,List.mem_range.mpr h.2.1,rfl⟩,
    _,⟨t.2.2,List.mem_range.mpr h.2.2,rfl⟩,rfl⟩

/-! ### Wirkung -/

def moveForms (rs : Code) (gs : List (Bool × Bool)) (ns : List ℕ) : List TRow × List (Form × ℕ) :=
  (withTails one rs gs 0,ns.map fun m => (((0,0),0),m))

/-- Prüfung einer Matrix T zum Paar (α,ν); ns = Codes von α⁻¹(x_i), Rs = Randanteile. -/
def moveOk (rs : Code) (gs : List (Bool × Bool)) (J : ℕ) (zs bs : List Vec) (ns : List ℕ) (ν : Bool × Bool)
    (T Rs : List Vec) : Bool :=
  let p := sides (smul (withTails one rs gs 0)) rs (ns.map fun m => (((0,0),0),m))
  let M := cols J (p.map fun q => fact ν (diff q))
  p.all Same && ns.all (· < 2^rs.length) && Nat.beq T.length zs.length &&
  (List.range zs.length).all fun j =>
    let c := Rs.getD j (0,0)
    let t := T.getD j (0,0)
    let z := zs.getD j (0,0)
    Fits rs.length c && comb M z.1 z.2 == plus (comb zs t.1 t.2) (comb bs c.1 c.2)

theorem Space.acts (S : Space φ rs xs gs J zs bs ps a mb mp cs) {c : ℕ → cocycles φ}
    (hc : Basis φ rs xs J zs c) (g : pairs φ) (ns : List ℕ) (ν : Bool × Bool) (T Rs : List Vec)
    (hg : xs.map g.val.1.symm = ns.map (PC.word xs)) (hν : ∀ a, g.val.2 a = actA ν a)
    (h : moveOk rs gs J zs bs ns ν T Rs = true) :
    Acts zs.length (fun j => (QuotientAddGroup.mk (c j) : Classes φ)) T g := by
  simp only [moveOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h3,fun j hj => ?_⟩
  obtain ⟨h5,h6⟩ := h4 j hj
  change QuotientAddGroup.mk (g • c j) = _
  rw [class_val]
  apply S.class_eq
  have hl := Relations.length S.frame.pres.rels
  have hlen : ns.length = xs.length := by simpa using (congrArg List.length hg).symm
  set Ds := (sides (smul (withTails one rs gs 0)) rs (ns.map fun m => (((0,0),0),m))).map fun q => fact ν (diff q)
  have hD : Ds.length = J := by
    have := forms_length (withTails one rs gs 0) (ns.map fun m => (((0,0),0),m)) (by simp [hlen]) S.frame
    simpa [Ds,forms] using this
  have key : TL rs xs J φ (g • c j) = lin (cols J Ds) (row (zs.getD j (0,0))) := by
    rw [← (hc j hj).2]
    change emb J _ = lin _ (emb J _)
    rw [← emb_list,hD]
    congr 1
    funext i
    rw [S.frame.move (hc j hj).1 g ns h2 hg h1 i,hν]
    simp only [listVal,forms,Ds,List.getElem?_map]
    cases (sides (smul (withTails one rs gs 0)) rs (ns.map fun m => (((0,0),0),m)))[i]? with
    | none => simp
    | some q => simp [ev_act]
  rw [key,hc.value]
  have h7 := congrArg row h6
  rw [row_comb,row_plus,Prod.mk.eta] at h7
  rw [h7,add_sub_cancel_left]
  exact S.comb_mem _ h5

end Gruppen2048.Fifth
