module

public import Gruppen2048.FifthRealize
public import Gruppen2048.PcLayerMarkProject

/-! H²(Q,K) als berechenbares Modul: Realisierung, Ränder, Gleichungen und Wirkung der Paare. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Ext Descent

variable {Q : Type} [Group Q] {φ : Q →* AddAut K} {rs : Code} {xs : List Q} {gs : List (Bool × Bool)} {J : ℕ}

/-! ### Realisierung -/

def acode (N : ℕ) (a : K) : ℕ := 2^N * (a.2.val + 2*a.1.val)
def units (N : ℕ) : List ℕ := (List.range N).map (2^·)

def codeOk (rs : Code) (gs : List (Bool × Bool)) (J : ℕ) (z : Vec) (RS : Code) : Bool :=
  let f := PC.mul RS
  let c := acode rs.length
  ok RS && Nat.beq RS.length (rs.length+3) && checks (PC.mul rs) RS (units rs.length ++ List.replicate 3 0) &&
  decide (∀ a b : K, f (c a) (c b) = c (a+b)) &&
  ((List.range rs.length).all fun i => decide (∀ a : K, f (2^i) (c a) = f (c (actA (gs.getD i (false,false)) a)) (2^i))) &&
  tailsOk f c (unp J z) rs (units rs.length) 0

theorem units_word {G : Type} [Group G] (ys : List G) (N : ℕ) (h : N ≤ ys.length) :
    (units N).map (PC.word ys) = ys.take N := by
  apply List.ext_getElem (by simp [units,h])
  intro i h1 h2
  have h3 : i < N := by simpa [units] using h1
  simp only [units,List.getElem_map,List.getElem_range,List.getElem_take]
  exact PC.word_single ys i (by omega)

theorem acode_inj (N : ℕ) {a b : K} (h : acode N a = acode N b) : a = b := by
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos N) h
  have key : ∀ a b : K, a.2.val + 2*a.1.val = b.2.val + 2*b.1.val → a = b := by decide
  exact key a b h1

theorem acode_lt (N : ℕ) (a : K) : acode N a < 2^(N+3) := by
  have : a.2.val + 2*a.1.val < 8 := by revert a; decide
  rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left this (Nat.two_pow_pos N)

theorem code_cocycle (F : Frame φ rs xs gs J) (z : Vec) (hz : Fits J z = true) (RS : Code)
    (h : codeOk rs gs J z RS = true) :
    ∃ f : cocycles φ, Normal rs.length xs f ∧ TL rs xs J φ f = row z := by
  simp only [codeOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2
  obtain ⟨G,_,zs,hG⟩ := realizes_of_ok h1
  have hl := Relations.length F.pres.rels
  have hzl : zs.length = rs.length + 3 := (Relations.length hG.rels).trans h2
  have hu : (units rs.length).map (PC.word xs) = xs := by
    rw [units_word xs _ hl.ge,← hl,List.take_length]
  let p : G →* Q := hG.lift (F.pres.rels.of_checks h3)
  have hp : zs.map p = xs ++ List.replicate 3 1 := by
    rw [show zs.map p = _ from hG.map_lift _,List.map_append,hu]
    congr 1
    simp [PC.word_zero]
  have hpw (n : ℕ) : p (PC.word zs n) = PC.word xs (n % 2^rs.length) := by
    rw [← hl,← word_append_replicate_one xs 3 n,← hp]; exact (PC.word_map p zs n).symm
  let ι : Multiplicative K →* G := {
    toFun a := PC.word zs (acode rs.length a.toAdd)
    map_one' := by
      change PC.word zs (acode rs.length 0) = 1
      rw [show acode rs.length 0 = 0 from rfl,PC.word_zero]
    map_mul' a b := by
      change PC.word zs (acode rs.length (a.toAdd + b.toAdd)) = _
      rw [← h4,hG.rels.word_mul] }
  have hy : ((units rs.length).map (PC.word zs)).map p = xs := by
    rw [units_word zs _ (by omega),List.map_take,hp,← hl]; simp
  have hrel := tails_ok hG.rels (acode rs.length) (unp J z) rs (units rs.length) 0 h6
  have hcount : (relators rs ((units rs.length).map (PC.word zs))).length = J := by
    rw [← F.count]
    exact relators_length _ _ _ (by simp [units,hl])
  obtain ⟨f,hf,ht⟩ := realize (φ := φ) F.bounded F.pres p ι
    (fun a b hab => acode_inj rs.length (hG.unique (by rw [h2]; exact acode_lt _ _) (by rw [h2]; exact acode_lt _ _) hab))
    (fun g hg => by
      obtain ⟨n,hn⟩ := hG.exists_word_eq g
      have hn' : PC.word zs (n % 2^RS.length) = g := by rw [Relations.word_mod_code hG.rels,hn]
      have hlt := Nat.mod_lt n (Nat.two_pow_pos RS.length)
      generalize n % 2^RS.length = m at hn' hlt
      rw [← hn',hpw] at hg
      have h0 : m % 2^rs.length = 0 := F.pres.unique (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
        (by rw [hg,PC.word_zero])
      obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      have hk : k < 8 := by
        rw [h2,pow_add] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
      have key : ∀ k < 8, ∃ a : K, a.2.val + 2*a.1.val = k := by decide
      obtain ⟨a,ha⟩ := key k hk
      exact ⟨a,by change PC.word zs (2^rs.length * (a.2.val + 2*a.1.val)) = g; rw [ha,hn']⟩)
    (fun a => by
      change p (PC.word zs (2^rs.length * _)) = 1
      rw [hpw,Nat.mul_mod_right,PC.word_zero])
    _ hy (fun i h h' a => by
      have hi : i < rs.length := hl ▸ h'
      have h7 := congrArg (PC.word zs) (h5 i hi a)
      rw [hG.rels.word_mul,hG.rels.word_mul] at h7
      have h8 : ((units rs.length).map (PC.word zs))[i] = PC.word zs (2^i) := by simp [units]
      rw [h8,F.flags i h' (F.len.symm ▸ hi)]
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (F.len.symm ▸ hi)] at h7
      exact h7)
    (unp J z) (fun j hj => by rw [hrel j hj,zero_add]; rfl)
  refine ⟨f,hf,?_⟩
  change emb J (tl rs xs f) = _
  rw [← emb_unp J z hz]
  congr 1
  funext j
  by_cases hj : j < J
  · exact ht j (hcount.symm ▸ hj)
  · rw [tl_out F f (not_lt.mp hj)]; simp [unp,hj]

/-! ### Erzeugnisse -/

/-- Die hinteren Zeilen gehören zu 2y und zählen nur doppelt. -/
def evens (N : ℕ) (T : List Vec) : List Vec := T.take N ++ (T.drop N).map twice

theorem even_mem (N : ℕ) (T : List Vec) (hT : T.length = N+N) (v : ℕ → K) :
    lin T (emb N v) ∈ span (evens N T) := by
  have e : lin T (emb N v) = ∑ j ∈ Finset.range (N+N), fun i => emb N v j * row (T.getD j (0,0)) i := by
    funext i; rw [Finset.sum_apply,lin,hT]
  rw [e]
  refine AddSubgroup.sum_mem _ fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have hjT : j < T.length := hT ▸ hj
  have hg : T.getD j (0,0) = T[j] := by simp [List.getD_eq_getElem?_getD,hjT]
  by_cases h : j < N
  · have hm : row T[j] ∈ span (evens N T) := row_mem (List.mem_append_left _
      (List.mem_take_iff_getElem.mpr ⟨j,by omega,rfl⟩))
    have : (fun i => emb N v j * row (T.getD j (0,0)) i) = (emb N v j).val • row T[j] := by
      funext i; rw [hg,Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_zmod_val]
    rw [this]; exact AddSubgroup.nsmul_mem _ hm _
  · have hm : row (twice T[j]) ∈ span (evens N T) := row_mem (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_drop_iff_getElem.mpr ⟨j-N,by omega,by congr 1; omega⟩)))
    have hv : emb N v j = dbl (v (j-N)).2 := by simp [emb,h]; omega
    have h2 : ∀ y : ZMod 2, dbl y = 0 ∨ dbl y = 2 := by decide
    rcases h2 (v (j-N)).2 with h3 | h3
    · have : (fun i => emb N v j * row (T.getD j (0,0)) i) = 0 := by funext i; rw [hv,h3,zero_mul]; rfl
      rw [this]; exact zero_mem _
    · have : (fun i => emb N v j * row (T.getD j (0,0)) i) = row (twice T[j]) := by
        rw [row_twice]; funext i; rw [hv,h3,hg,two_mul]; rfl
      rwa [this]

theorem lin_unit (T : List Vec) (j : ℕ) (h : j < T.length) : lin T (row (2^j,0)) = row T[j] := by
  funext i
  rw [lin,Finset.sum_eq_single j]
  · rw [row_unit]; simp [List.getD_eq_getElem?_getD,h]
  · intro k _ hk; rw [row_unit,if_neg hk,zero_mul]
  · intro hn; exact absurd (Finset.mem_range.mpr h) hn

theorem lin_twice (T : List Vec) (j : ℕ) (h : j < T.length) : lin T (row (0,2^j)) = row (twice T[j]) := by
  rw [show ((0,2^j) : Vec) = twice (2^j,0) from rfl,row_twice,lin_add,lin_unit T j h,← row_twice]

/-- Bild eines geraden Erzeugnisses. -/
theorem lin_evens (N : ℕ) (T : List Vec) (hT : T.length = N+N) :
    (span (evens N ((List.range (N+N)).map fun j => (2^j,0)))).map (linHom T) = span (evens N T) := by
  rw [span,span,AddMonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hx
      simp only [List.length_map,List.length_range] at hj
      refine ⟨T[j]'(by omega),List.mem_append_left _ (List.mem_take_iff_getElem.mpr ⟨j,by omega,rfl⟩),?_⟩
      simp only [List.getElem_map,List.getElem_range]
      exact (lin_unit T j (by omega)).symm
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp hu
      simp only [List.length_map,List.length_range] at hj
      refine ⟨twice (T[N+j]'(by omega)),List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_drop_iff_getElem.mpr ⟨j,by omega,rfl⟩)),?_⟩
      simp only [List.getElem_map,List.getElem_range]
      exact (lin_twice T _ (by omega)).symm
  · rintro ⟨x,hx,rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hx
      refine ⟨_,⟨(2^j,0),List.mem_append_left _ (List.mem_take_iff_getElem.mpr ⟨j,by simp; omega,by simp⟩),rfl⟩,?_⟩
      exact lin_unit T j (by omega)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp hu
      refine ⟨_,⟨twice (2^(N+j),0),List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_drop_iff_getElem.mpr ⟨j,by simp; omega,by simp⟩)),rfl⟩,?_⟩
      exact lin_twice T _ (by omega)

theorem lin_id (N : ℕ) (v : ℕ → K) : lin ((List.range (N+N)).map fun j => (2^j,0)) (emb N v) = emb N v := by
  funext i
  simp only [lin,List.length_map,List.length_range]
  by_cases h : i < N+N
  · rw [Finset.sum_eq_single i]
    · simp [List.getD_eq_getElem?_getD,h,row_unit]
    · intro k hk hki
      simp [List.getD_eq_getElem?_getD,Finset.mem_range.mp hk,row_unit,Ne.symm hki]
    · intro hn; exact absurd (Finset.mem_range.mpr h) hn
  · rw [Finset.sum_eq_zero]
    · have h1 : ¬ i < N := by omega
      have h2 : ¬ i < 2*N := by omega
      simp [emb,h1,h2]
    · intro k hk
      have hk := Finset.mem_range.mp hk
      simp [List.getD_eq_getElem?_getD,hk,row_unit]; intro h3; omega

/-! ### Ränder -/

def edgeEls (N : ℕ) : List (Form × ℕ) := (List.range N).map fun i => (one i,2^i)
def edgeRows (rs : Code) (gs : List (Bool × Bool)) : List TRow := withTails (fun _ => ((0,0),0)) rs gs 0

theorem forms_length (trs : List TRow) (els : List (Form × ℕ)) (hl : els.length = xs.length)
    (F : Frame φ rs xs gs J) : (forms trs rs els).length = J := by
  have h : ∀ (rs : Code) (els : List (Form × ℕ)) (xs : List Q), els.length = xs.length →
      (sides (smul trs) rs els).length = (relators rs xs).length := by
    intro rs
    induction rs with
    | nil => intro els xs _; simp [sides,relators]
    | cons r rs ih =>
      intro els xs h
      cases els <;> cases xs
      · rfl
      · cases h
      · cases h
      · have h' := Nat.succ.inj h
        simp only [sides,relators,List.length_cons,List.length_append,List.length_zipWith,h',ih _ _ h']
  rw [forms,List.length_map,h rs els xs hl,F.count]

theorem cols_length (N : ℕ) (Ds : List Form) : (cols N Ds).length = N+N := by simp [cols]

theorem exists_lift (hp : PC.Presents rs xs) (d : ℕ → K) :
    ∃ c : Q → K, c 1 = 0 ∧ ∀ i (h : i < xs.length), c xs[i] = d i := by
  classical
  have hl := Relations.length hp.rels
  have inj : ∀ i (h : i < xs.length) j (h' : j < xs.length), xs[i] = xs[j] → i = j := by
    intro i h j h' he
    rw [← PC.word_single xs i h,← PC.word_single xs j h'] at he
    exact Nat.pow_right_injective (le_refl 2) (hp.unique (Nat.pow_lt_pow_right one_lt_two (hl ▸ h))
      (Nat.pow_lt_pow_right one_lt_two (hl ▸ h')) he)
  have ne : ∀ i (h : i < xs.length), xs[i] ≠ 1 := by
    intro i h he
    rw [← PC.word_single xs i h,← PC.word_zero xs] at he
    exact (Nat.two_pow_pos i).ne' (hp.unique (Nat.pow_lt_pow_right one_lt_two (hl ▸ h)) (Nat.two_pow_pos _) he)
  refine ⟨fun x => if h : ∃ i, ∃ h : i < xs.length, xs[i] = x then d h.choose else 0,?_,?_⟩
  · dsimp only
    rw [dite_eq_right]; rintro ⟨i,h,he⟩; exact ne i h he
  · intro i h
    have hex : ∃ k, ∃ h : k < xs.length, xs[k] = xs[i] := ⟨i,h,rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    obtain ⟨h1,h2⟩ := hex.choose_spec
    rw [inj _ h1 i h h2]

theorem TL_edges (F : Frame φ rs xs gs J)
    (hs : ∀ p ∈ sides (smul (edgeRows rs gs)) rs (edgeEls rs.length), Same p = true) :
    (edges φ).map (TL rs xs J φ) =
      span (evens rs.length (cols rs.length (forms (edgeRows rs gs) rs (edgeEls rs.length)))) := by
  have hl := Relations.length F.pres.rels
  set Ds := forms (edgeRows rs gs) rs (edgeEls rs.length)
  have hD : Ds.length = J := forms_length _ _ (by simp [edgeEls,hl]) F
  have key (c : Q → K) (hc : c 1 = 0) (d : ℕ → K) (hd : ∀ i (h : i < xs.length), c xs[i] = d i) :
      TL rs xs J φ ⟨edge φ c,edge_mem φ hc⟩ = lin (cols rs.length Ds) (emb rs.length d) := by
    rw [← emb_list,hD]
    change emb J _ = _
    congr 1
    funext j
    rw [F.edge c hc hs j]
    have : ∀ D : Form, ev rs.length (fun i => (xs[i]?.map c).getD 0) D = ev rs.length d D := by
      intro D
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i < xs.length := hl ▸ Finset.mem_range.mp hi
      simp [hi,hd i hi]
    simp only [listVal]
    congr 2
    funext D; exact this D
  apply le_antisymm
  · rintro _ ⟨f,⟨c,hc,hf⟩,rfl⟩
    have e : f = ⟨edge φ c,edge_mem φ hc⟩ := Subtype.ext hf
    rw [e,key c hc (fun i => (xs[i]?.map c).getD 0) (fun i h => by simp [h])]
    exact even_mem _ _ (cols_length _ _) _
  · have he := lin_evens rs.length (cols rs.length Ds) (cols_length _ _)
    rw [← he,span,AddMonoidHom.map_closure,AddSubgroup.closure_le]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hx' : ∃ d : ℕ → K, row x = emb rs.length d := by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hx
        simp only [List.length_map,List.length_range] at hj
        refine ⟨unp rs.length (2^j,0),?_⟩
        simp only [List.getElem_map,List.getElem_range]
        refine (emb_unp _ _ ?_).symm
        simp only [Fits,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨Nat.pow_lt_pow_right one_lt_two (by omega),Nat.two_pow_pos _⟩
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp hu
        simp only [List.length_map,List.length_range] at hj
        refine ⟨unp rs.length (0,2^(rs.length+j)),?_⟩
        simp only [List.getElem_map,List.getElem_range]
        refine (emb_unp _ _ ?_).symm
        simp only [Fits,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨Nat.two_pow_pos _,Nat.pow_lt_pow_right one_lt_two (by omega)⟩
    obtain ⟨d,hd⟩ := hx'
    obtain ⟨c,hc,hcd⟩ := exists_lift F.pres d
    exact ⟨⟨edge φ c,edge_mem φ hc⟩,⟨c,hc,rfl⟩,by rw [key c hc d hcd,hd]; rfl⟩

end Gruppen2048.Fifth
