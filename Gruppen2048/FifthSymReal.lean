module

public import Gruppen2048.FifthSymMove
public import Gruppen2048.FifthRealize
public import Gruppen2048.PcConstruct
public import Gruppen2048.PcAction

/-! Realisierung im symbolischen Kalkül: Erfüllen Relatorwerte die endlich vielen Konsistenzformen, so gibt es
die Erweiterungsgruppe und damit einen normalen Kozykel mit genau diesen Werten. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext

/-! ### Rechenbare Bedingungen -/

abbrev Pt := Form × ℕ

/-- Bild unter der neuen Zeile. -/
def tw (f : Pt → Pt → Pt) (g : ℕ) (zs : List Pt) (p : Pt) : Pt := f (fact g p.1,0) (seval f zs p.2)

def condR (f : Pt → Pt → Pt) (g : ℕ) : List TRow → List Pt → List (Pt × Pt)
  | s::ss,z::zs => (f z z,tw f g zs s.sq) ::
      (List.zipWith (fun y v => (f z y,f (tw f g zs v) z)) zs s.images ++ condR f g ss zs)
  | _,_ => []

def stepConds (f : Pt → Pt → Pt) (r : TRow) (rs : List TRow) : List (Pt × Pt) :=
  condR f r.flag rs r.images ++ (tw f r.flag r.images r.sq,r.sq) ::
    r.images.mapIdx (fun i v => (f (tw f r.flag r.images v) r.sq,f r.sq (((0,0),0),2^i)))

def allConds : List TRow → List (Pt × Pt)
  | [] => []
  | r::rs => stepConds (smul rs) r rs ++ allConds rs

def flagR (trs : List TRow) : List TRow → List Pt → Bool
  | s::ss,z::zs => (factw trs z.2 (one 0) == fact s.flag (one 0)) && Nat.beq s.images.length zs.length && flagR trs ss zs
  | [],[] => true
  | _,_ => false

def flagOk : List TRow → Bool
  | [] => true
  | r::rs => flagR rs rs r.images && (factw rs r.sq.2 (one 0) == one 0) && flagOk rs

/-! ### Volle Erweiterungen -/

variable {A : Type} [AddCommGroup A] {O : Op A} {J : ℕ} {t : ℕ → A}

variable (O) in
def actw : List TRow → ℕ → A →+ A
  | [],_ => AddMonoidHom.id A
  | r::rs,n => (actw rs (n >>> 1)).comp (if n.testBit 0 then actA O r.flag else AddMonoidHom.id A)

theorem ev_factw (hJ : J ≤ 40) : ∀ (rs : List TRow) (n : ℕ) (F : Form),
    ev O J t (factw rs n F) = actw O rs n (ev O J t F)
  | [],_,_ => rfl
  | r::rs,n,F => by
    rw [factw,ev_factw hJ rs,actw,AddMonoidHom.comp_apply]
    cases n.testBit 0
    · rfl
    · simp only [ite_true]; rw [ev_act O J t hJ]

theorem ev_unit (a : A) : ev O 1 (fun _ => a) (one 0) = a := ev_one O 1 _ 0 one_pos

theorem actw_of (rs : List TRow) (n g : ℕ) (h : factw rs n (one 0) = fact g (one 0)) (a : A) :
    actw O rs n a = actA O g a := by
  have := congrArg (ev O 1 (fun _ => a)) h
  rwa [ev_factw (by omega),ev_act O 1 _ (by omega),ev_unit] at this

theorem actw_one (rs : List TRow) (n : ℕ) (h : factw rs n (one 0) = one 0) (a : A) : actw O rs n a = a := by
  have := congrArg (ev O 1 (fun _ => a)) h
  rwa [ev_factw (by omega),ev_unit] at this

section
variable {G : Type} [Group G] {ι : Multiplicative A →* G}

theorem TRel.length : ∀ {rs : List TRow} {ys : List G}, TRel O J t ι rs ys → ys.length = rs.length
  | [],[],_ => rfl
  | _::_,_::_,h => congrArg Nat.succ (TRel.length h.1)
  | [],_::_,h => h.elim
  | _::_,[],h => h.elim

theorem word_actw : ∀ {rs : List TRow} {ys : List G}, TRel O J t ι rs ys → ∀ n a,
    PC.word ys n * ι (.ofAdd a) = ι (.ofAdd (actw O rs n a)) * PC.word ys n
  | [],[],_,n,a => by simp [PC.word,actw]
  | r::rs,y::ys,h,n,a => by
    rw [word_bit,actw,mul_assoc]
    cases n.testBit 0
    · simp only [Bool.false_eq_true,ite_false,one_mul,mul_one]
      exact word_actw h.1 _ _
    · simp only [ite_true,AddMonoidHom.comp_apply]
      rw [h.2.1,← mul_assoc,word_actw h.1,mul_assoc]
  | [],_::_,h,_,_ => h.elim
  | _::_,[],h,_,_ => h.elim

theorem word_mod_list : ∀ (ys : List G) (n : ℕ), PC.word ys (n % 2^ys.length) = PC.word ys n
  | [],_ => rfl
  | y::ys,n => by
    rw [word_bit,word_bit y ys n,← word_mod_list ys (n >>> 1)]
    have h1 : (n % 2^(y::ys).length) >>> 1 = (n >>> 1) % 2^ys.length := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,List.length_cons]
      congr 1; simp only [decide_eq_decide]; omega
    have h2 : (n % 2^(y::ys).length).testBit 0 = n.testBit 0 := by
      rw [Nat.testBit_mod_two_pow]; simp
    rw [h1,h2]

theorem TRel.map {H : Type} [Group H] (p : G →* H) : ∀ {rs : List TRow} {ys : List G}, TRel O J t ι rs ys →
    TRel O J t (p.comp ι) rs (ys.map p)
  | [],[],_ => trivial
  | r::rs,y::ys,h => by
    have hv (q : Pt) : val O J t (p.comp ι) (ys.map p) q = p (val O J t ι ys q) := by
      rw [val,val,map_mul,PC.word_map]; rfl
    refine ⟨TRel.map p h.1,fun a => ?_,?_,?_⟩
    · simpa using congrArg p (h.2.1 a)
    · rw [hv,← h.2.2.1,map_mul]
    · have := congrArg (List.map p) h.2.2.2
      rw [List.map_map,List.map_map] at this
      rw [List.map_map]
      refine Eq.trans ?_ (this.trans ?_)
      · exact List.map_congr_left fun z _ => by simp
      · exact List.map_congr_left fun q _ => (hv q).symm
  | [],_::_,h => h.elim
  | _::_,[],h => h.elim
end

/-- Jedes Element ist eindeutig Kernanteil mal Normalwort. -/
structure Full (O : Op A) (J : ℕ) (t : ℕ → A) (rs : List TRow) {G : Type} [Group G] (ι : Multiplicative A →* G)
    (ys : List G) : Prop where
  rel : TRel O J t ι rs ys
  uniq : ∀ a b m n, m < 2^rs.length → n < 2^rs.length →
    ι (.ofAdd a) * PC.word ys m = ι (.ofAdd b) * PC.word ys n → a = b ∧ m = n
  surj : ∀ g, ∃ a m, m < 2^rs.length ∧ g = ι (.ofAdd a) * PC.word ys m

section
variable {G K : Type} [Group G] [Group K] {ι : Multiplicative A →* G} {κ : Multiplicative A →* K}
  {rs : List TRow} {ys : List G} {zs : List K}

theorem Full.lift (hJ : J ≤ 40) (h : Full O J t rs ι ys) (h' : TRel O J t κ rs zs) :
    ∃ p : G →* K, (∀ a, p (ι a) = κ a) ∧ ys.map p = zs := by
  choose A' M hM he using h.surj
  have hy := TRel.length h.rel
  have hz := TRel.length h'
  have key (a : A) (m : ℕ) : κ (.ofAdd (A' (ι (.ofAdd a) * PC.word ys m))) * PC.word zs (M (ι (.ofAdd a) * PC.word ys m)) =
      κ (.ofAdd a) * PC.word zs m := by
    have h1 := he (ι (.ofAdd a) * PC.word ys m)
    conv_lhs at h1 => rw [← word_mod_list ys m,hy]
    obtain ⟨h2,h3⟩ := h.uniq _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (hM _) h1
    rw [← h2,← h3,← hz,word_mod_list]
  have mulw (m n : ℕ) : ∃ (b : A) (k : ℕ), PC.word ys m * PC.word ys n = ι (.ofAdd b) * PC.word ys k ∧
      PC.word zs m * PC.word zs n = κ (.ofAdd b) * PC.word zs k := by
    have e1 := smul_val hJ rs ys h.rel (((0,0),0),m) (((0,0),0),n)
    have e2 := smul_val hJ rs zs h' (((0,0),0),m) (((0,0),0),n)
    refine ⟨ev O J t (smul rs (((0,0),0),m) (((0,0),0),n)).1,(smul rs (((0,0),0),m) (((0,0),0),n)).2,?_,?_⟩
    · simpa [val,ev_zero] using e1.symm
    · simpa [val,ev_zero] using e2.symm
  let p : G →* K := {
    toFun g := κ (.ofAdd (A' g)) * PC.word zs (M g)
    map_one' := by
      have := key 0 0
      simpa [PC.word_zero] using this
    map_mul' g g' := by
      obtain ⟨a,m,-,rfl⟩ := h.surj g
      obtain ⟨b,n,-,rfl⟩ := h.surj g'
      obtain ⟨c,k,h1,h2⟩ := mulw m n
      have e1 : ι (.ofAdd a) * PC.word ys m * (ι (.ofAdd b) * PC.word ys n) =
          ι (.ofAdd (a + actw O rs m b + c)) * PC.word ys k := by
        rw [mul_assoc,← mul_assoc (PC.word ys m),word_actw h.rel,mul_assoc _ (PC.word ys m),h1]
        simp only [ofAdd_add,map_mul,mul_assoc]
      have e2 : κ (.ofAdd a) * PC.word zs m * (κ (.ofAdd b) * PC.word zs n) =
          κ (.ofAdd (a + actw O rs m b + c)) * PC.word zs k := by
        rw [mul_assoc,← mul_assoc (PC.word zs m),word_actw h',mul_assoc _ (PC.word zs m),h2]
        simp only [ofAdd_add,map_mul,mul_assoc]
      rw [e1,key,key,key,e2] }
  have hp (a : A) (m : ℕ) : p (ι (.ofAdd a) * PC.word ys m) = κ (.ofAdd a) * PC.word zs m := key a m
  refine ⟨p,fun a => ?_,?_⟩
  · have := hp a.toAdd 0
    simpa [PC.word_zero] using this
  · apply List.ext_getElem (by simp [hy,hz])
    intro i h1 h2
    have h3 : i < ys.length := by simpa using h1
    have := hp 0 (2^i)
    rw [ofAdd_zero,map_one,map_one,one_mul,one_mul,PC.word_single ys i h3,PC.word_single zs i h2] at this
    simpa using this
end

/-! ### Ein Schritt -/

theorem swap {H : Type} [Group H] (ι : Multiplicative A →* H) (a b : A) (x : H) :
    ι (.ofAdd a) * (ι (.ofAdd b) * x) = ι (.ofAdd b) * (ι (.ofAdd a) * x) := by
  rw [← mul_assoc,← mul_assoc,← ι.map_mul,← ι.map_mul,mul_comm]

theorem mem_zip {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) (i : ℕ) (h : i < l.length) (h' : i < m.length) :
    f l[i] m[i] ∈ List.zipWith f l m :=
  List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zipWith]; exact lt_min h h',List.getElem_zipWith⟩

theorem mem_idx {α β : Type} (f : ℕ → α → β) (l : List α) (i : ℕ) (h : i < l.length) : f i l[i] ∈ l.mapIdx f :=
  List.mem_iff_getElem.mpr ⟨i,by rw [List.length_mapIdx]; exact h,List.getElem_mapIdx⟩

theorem pair_eq_of {H : Type} [Group H] {ι : Multiplicative A →* H} (ys : List H) (p : Pt × Pt) (hs : Same p = true)
    (h : ev O J t (diff p) = 0) : val O J t ι ys p.1 = val O J t ι ys p.2 := by
  have := diff_val (O := O) (J := J) (t := t) (ι := ι) ys p hs
  rw [h,ofAdd_zero,map_one,mul_inv_eq_one] at this
  exact this

section
variable {H : Type} [Group H] {ι : Multiplicative A →* H} {trs : List TRow} {ys : List H}

/-- Der Kern mit der Wirkung der neuen Zeile. -/
def turn (O : Op A) (ι : Multiplicative A →* H) (g : ℕ) : Multiplicative A →* H :=
  ι.comp (AddMonoidHom.toMultiplicative (actA O g))

theorem turn_val (hJ : J ≤ 40) (h : TRel O J t ι trs ys) (g : ℕ) (zs : List Pt) (p : Pt) :
    val O J t (turn O ι g) (zs.map (val O J t ι ys)) p = val O J t ι ys (tw (smul trs) g zs p) := by
  have hm := smul_val hJ trs ys h
  rw [tw,hm,seval_val ys hm,val,val,PC.word_zero,mul_one,ev_act O J t hJ]; rfl

theorem trel_twist (hJ : J ≤ 40) (h : TRel O J t ι trs ys) (g : ℕ) : ∀ (ss : List TRow) (zs : List Pt),
    flagR trs ss zs = true → (∀ p ∈ condR (smul trs) g ss zs, Same p = true ∧ ev O J t (diff p) = 0) →
    TRel O J t (turn O ι g) ss (zs.map (val O J t ι ys))
  | [],[],_,_ => trivial
  | s::ss,z::zs,hf,hc => by
    have hm := smul_val hJ trs ys h
    rw [flagR,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at hf
    obtain ⟨⟨h1,h2⟩,h3⟩ := hf
    have h2 := Nat.eq_of_beq_eq_true h2
    simp only [condR,List.mem_cons,List.mem_append] at hc
    refine ⟨trel_twist hJ h g ss zs h3 fun p hp => hc p (.inr (.inr hp)),fun a => ?_,?_,?_⟩
    · change val O J t ι ys z * ι (.ofAdd (actA O g a)) = ι (.ofAdd (actA O g (actA O s.flag a))) * _
      have hcom : actA O s.flag (actA O g a) = actA O g (actA O s.flag a) := by
        simp only [actA]
        split <;> split <;> simp only [AddMonoidHom.add_apply,AddMonoidHom.id_apply,map_add,O.sq,add_zero]
        abel
      rw [val,mul_assoc,word_actw h,actw_of trs z.2 s.flag h1,hcom,swap]
    · obtain ⟨h4,h5⟩ := hc _ (.inl rfl)
      have e := pair_eq_of (O := O) (J := J) (t := t) (ι := ι) ys _ h4 h5
      exact (hm z z).symm.trans (e.trans (turn_val hJ h g zs s.sq).symm)
    · apply List.ext_getElem (by simp [h2])
      intro i h4 h5
      have h6 : i < zs.length := by simpa using h4
      have h7 : i < s.images.length := by simpa using h5
      obtain ⟨h8,h9⟩ := hc _ (.inr (.inl (mem_zip (fun y v => (smul trs z y,smul trs (tw (smul trs) g zs v) z)) zs s.images i h6 h7)))
      have e := pair_eq_of (O := O) (J := J) (t := t) (ι := ι) ys _ h8 h9
      have e := (hm z zs[i]).symm.trans (e.trans (hm (tw (smul trs) g zs s.images[i]) z))
      rw [← turn_val hJ h g zs] at e
      rw [List.getElem_map,List.getElem_map,List.getElem_map,mul_inv_eq_iff_eq_mul]
      exact e
  | [],_::_,h,_ => by simp [flagR] at h
  | _::_,[],h,_ => by simp [flagR] at h

theorem act_act (g : ℕ) (a : A) : actA O g (actA O g a) = a := by
  simp only [actA]; split
  · simp only [AddMonoidHom.add_apply,AddMonoidHom.id_apply,map_add,O.sq,add_zero]
    rw [add_assoc,O.two,add_zero]
  · rfl

theorem Full.step (hJ : J ≤ 40) (h : Full O J t trs ι ys) (r : TRow)
    (hf : flagR trs trs r.images = true) (hg : factw trs r.sq.2 (one 0) = one 0)
    (hc : ∀ p ∈ stepConds (smul trs) r trs, Same p = true ∧ ev O J t (diff p) = 0) :
    ∃ (G : Type) (_ : Group G) (ι' : Multiplicative A →* G) (ys' : List G), Full O J t (r::trs) ι' ys' := by
  have hm := smul_val hJ trs ys h.rel
  have hy := TRel.length h.rel
  obtain ⟨z,hz⟩ : ∃ z, z = val O J t ι ys r.sq := ⟨_,rfl⟩
  obtain ⟨f,hfa,hfy⟩ := h.lift hJ (trel_twist hJ h.rel r.flag trs r.images hf fun p hp =>
    hc p (List.mem_append_left _ hp))
  have hlen : r.images.length = ys.length := by simpa using (congrArg List.length hfy).symm
  have hfv (p : Pt) : f (val O J t ι ys p) = val O J t ι ys (tw (smul trs) r.flag r.images p) := by
    rw [← turn_val hJ h.rel,← hfy,val,val,map_mul,hfa,PC.word_map]
  have hfz : f z = z := by
    obtain ⟨h1,h2⟩ := hc _ (List.mem_append_right _ List.mem_cons_self)
    have e := pair_eq_of (O := O) (J := J) (t := t) (ι := ι) ys _ h1 h2
    rw [hz]
    exact (hfv r.sq).trans e
  have hzi (a : A) : z * ι (.ofAdd a) = ι (.ofAdd a) * z := by
    rw [hz,val,mul_assoc,word_actw h.rel,actw_one trs _ hg,swap]
  have hsq : ∀ a, f (f a) * z = z * a := by
    intro b
    obtain ⟨a,m,-,rfl⟩ := h.surj b
    let q : H →* H := (MulAut.conj z).toMonoidHom
    have hq (x : H) : q x = z * x * z⁻¹ := rfl
    have h1 : ys.map (f.comp f) = ys.map q := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have h3 : i < ys.length := by simpa using h1
      have h4 : i < r.images.length := hlen ▸ h3
      simp only [List.getElem_map,MonoidHom.comp_apply,hq]
      have h5 : f ys[i] = val O J t ι ys r.images[i] := by
        have := congrArg (fun l => l[i]?) hfy
        simpa [h3,h4] using this
      have h6 : ys[i] = val O J t ι ys (((0,0),0),2^i) := by simp [val,ev_zero,PC.word_single ys i h3]
      obtain ⟨h7,h8⟩ := hc _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (mem_idx (fun i v => (smul trs (tw (smul trs) r.flag r.images v) r.sq,smul trs r.sq (((0,0),0),2^i))) r.images i h4)))
      have e' := pair_eq_of (O := O) (J := J) (t := t) (ι := ι) ys _ h7 h8
      have e' := (hm _ _).symm.trans (e'.trans (hm _ _))
      rw [h5,hfv,eq_mul_inv_iff_mul_eq,hz,h6]
      exact e'
    have h2 : f (f (PC.word ys m)) = z * PC.word ys m * z⁻¹ := by
      have h3 := PC.word_map (f.comp f) ys m
      rw [h1,PC.word_map] at h3
      exact h3.symm
    have h3 : f (f (ι (.ofAdd a))) = ι (.ofAdd a) := by
      rw [hfa]
      change f (ι (.ofAdd (actA O r.flag a))) = _
      rw [hfa]
      change ι (.ofAdd (actA O r.flag (actA O r.flag a))) = _
      rw [act_act]
    rw [map_mul,map_mul,h3,h2,← mul_assoc z,hzi]
    simp only [mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨τ,hτ⟩ := exists_mulEquiv_of_sq_conj hsq
  have h1 : ∀ a, τ (τ a) * z = z * a := fun a => by rw [hτ,hτ]; exact hsq a
  have h2 : τ z = z := by rw [hτ,hfz]
  let e := PcDouble.incl h1 h2
  let y := PcDouble.gen h1 h2
  have hw (n : ℕ) : PC.word (y :: ys.map e) n = (⟨PC.word ys (n >>> 1),n.testBit 0⟩ : PcDouble.Model τ z h1 h2) :=
    word_gen_cons h1 h2 ys n
  have he (a : A) (n : ℕ) : e (ι (.ofAdd a)) * PC.word (y :: ys.map e) n =
      (⟨ι (.ofAdd a) * PC.word ys (n >>> 1),n.testBit 0⟩ : PcDouble.Model τ z h1 h2) := by
    rw [hw]
    change (⟨ι (.ofAdd a),false⟩ : PcDouble.Model τ z h1 h2) * _ = _
    cases n.testBit 0
    · exact PcDouble.mk_ff _ _
    · exact PcDouble.mk_ft _ _
  have hrel := h.rel.map e
  have hev (p : Pt) : val O J t (e.comp ι) (ys.map e) p = e (val O J t ι ys p) := by
    rw [val,val,map_mul,PC.word_map]; rfl
  refine ⟨PcDouble.Model τ z h1 h2,inferInstance,e.comp ι,y :: ys.map e,⟨hrel,fun a => ?_,?_,?_⟩,?_,?_⟩
  · have h3 := PcDouble.gen_conj h1 h2 (ι (.ofAdd a))
    rw [mul_inv_eq_iff_eq_mul,hτ,hfa] at h3
    exact h3
  · rw [hev,← pow_two,← hz]; exact PcDouble.gen_sq h1 h2
  · rw [List.map_map]
    have h3 : (ys.map f).map e = (r.images.map (val O J t ι ys)).map e := by rw [hfy]
    rw [List.map_map,List.map_map] at h3
    refine Eq.trans ?_ (h3.trans ?_)
    · refine List.map_congr_left fun x _ => ?_
      have h4 := PcDouble.gen_conj h1 h2 x
      rw [hτ] at h4; exact h4
    · exact List.map_congr_left fun p _ => (hev p).symm
  · intro a b m n hm' hn' hab
    simp only [MonoidHom.comp_apply] at hab
    rw [he,he] at hab
    injection hab with h3 h4
    rw [List.length_cons,pow_succ] at hm' hn'
    obtain ⟨h5,h6⟩ := h.uniq a b (m >>> 1) (n >>> 1) (by rw [Nat.shiftRight_one]; omega) (by rw [Nat.shiftRight_one]; omega) h3
    refine ⟨h5,Nat.eq_of_testBit_eq fun i => ?_⟩
    cases i with
    | zero => exact h4
    | succ i =>
      have := congrArg (fun k => k.testBit i) h6
      simpa [Nat.testBit_shiftRight,add_comm] using this
  · rintro ⟨x,b⟩
    obtain ⟨a,m,hm',rfl⟩ := h.surj x
    refine ⟨a,Nat.bit b m,?_,?_⟩
    · rw [List.length_cons,pow_succ]; cases b <;> simp [Nat.bit] <;> omega
    · simp only [MonoidHom.comp_apply]
      rw [he]
      have h3 : Nat.bit b m >>> 1 = m := by cases b <;> simp [Nat.bit,Nat.shiftRight_succ]; omega
      have h4 : (Nat.bit b m).testBit 0 = b := by cases b <;> simp [Nat.bit]
      rw [h3,h4]
end

theorem full_exists (hJ : J ≤ 40) : ∀ (trs : List TRow), flagOk trs = true →
    (∀ p ∈ allConds trs, Same p = true ∧ ev O J t (diff p) = 0) →
    ∃ (G : Type) (_ : Group G) (ι : Multiplicative A →* G) (ys : List G), Full O J t trs ι ys
  | [],_,_ => by
    refine ⟨Multiplicative A,inferInstance,MonoidHom.id _,[],trivial,?_,fun g => ⟨g.toAdd,0,by simp,by simp [PC.word]⟩⟩
    intro a b m n hm hn h
    have h1 : m = 0 := by simpa using hm
    have h2 : n = 0 := by simpa using hn
    subst h1; subst h2
    exact ⟨by simpa [PC.word] using h,rfl⟩
  | r::trs,hf,hc => by
    rw [flagOk,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at hf
    obtain ⟨G,_,ι,ys,h⟩ := full_exists hJ trs hf.2 fun p hp => hc p (List.mem_append_right _ hp)
    exact h.step hJ r hf.1.1 hf.1.2 fun p hp => hc p (List.mem_append_left _ hp)

/-! ### Kozykel -/

variable {Q : Type} [Group Q] {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs : List ℕ}

theorem seval_zero (ys : List Q) (κ : Multiplicative A →* Q) (hκ : ∀ a, κ a = 1) (p : Pt) :
    val O J t κ ys p = PC.word ys p.2 := by rw [val,hκ,one_mul]

/-- Die Relationen von Q selbst, mit trivialem Kern. -/
theorem trel_quot : ∀ (rs : Code) (xs : List Q) (gs : List ℕ) (k : ℕ), gs.length = rs.length → Relations rs xs →
    TRel O J t (1 : Multiplicative A →* Q) (withTails one rs gs k) xs
  | [],[],[],_,_,_ => trivial
  | r::rs,x::xs,g::gs,k,hl,h => by
    refine ⟨trel_quot rs xs gs _ (Nat.succ.inj hl) h.1,fun a => by simp,?_,?_⟩
    · rw [seval_zero _ _ fun _ => rfl,← pow_two]; exact h.2.1
    · refine h.2.2.trans ?_
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [seval_zero xs (1 : Multiplicative A →* Q) fun _ => rfl]
  | [],_::_,_,_,_,h => h.elim
  | _::_,[],_,_,_,h => h.elim
  | [],[],_::_,_,h,_ => by cases h
  | _::_,_::_,[],_,h,_ => by cases h

theorem withTails_length (o : ℕ → Form) : ∀ (rs : Code) (gs : List ℕ) (k : ℕ), gs.length = rs.length →
    (withTails o rs gs k).length = rs.length
  | [],[],_,_ => rfl
  | r::rs,g::gs,k,h => congrArg Nat.succ (withTails_length o rs gs _ (Nat.succ.inj h))
  | [],_::_,_,h => by cases h
  | _::_,[],_,h => by cases h

/-- Relatorwerte aus den eingetragenen Formen. -/
theorem relators_of_trel {G : Type} [Group G] {ι : Multiplicative A →* G} (N : ℕ) :
    ∀ (rs : Code) (gs : List ℕ) (ys : List G) (k : ℕ), TRel O J t ι (withTails one rs gs k) ys →
      gs.length = rs.length → k + (relators rs ys).length ≤ N → N ≤ J →
      ∀ j (h : j < (relators rs ys).length), (relators rs ys)[j] = ι (.ofAdd (t (k+j)))
  | [],_,_,_,_,_,_,_,j,hj => by simp [relators] at hj
  | _::_,[],_,_,_,hl,_,_,_,_ => by cases hl
  | _::_,_::_,[],_,h,_,_,_,_,_ => h.elim
  | r::rs,g::gs,y::ys,k,h,hl,hN,hJ,j,hj => by
    obtain ⟨h1,-,h3,h4⟩ := h
    have hle := congrArg List.length h4
    simp only [List.length_map,List.length_mapIdx] at hle
    have hz : (List.zipWith (fun z m => y * z * y⁻¹ * (PC.word ys m)⁻¹) ys r.images).length = r.images.length := by simp [hle]
    have hlen : (relators (r::rs) (y::ys)).length = 1 + r.images.length + (relators rs ys).length := by
      rw [relators,List.length_cons,List.length_append,hz]; omega
    rw [hlen] at hN hj
    have hv (i m : ℕ) (hi : i < J) : val O J t ι ys (one i,m) = ι (.ofAdd (t i)) * PC.word ys m := by
      rw [val,ev_one O J t i hi]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [relators,List.getElem_cons_zero,add_zero]
      rw [mul_inv_eq_iff_eq_mul,pow_two,h3]
      exact hv k r.sq (by omega)
    · by_cases hjr : j < 1 + r.images.length
      · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj0
        have hi : i < r.images.length := by omega
        have h5 := congrArg (fun l => l[i]?) h4
        simp only [List.getElem?_map,List.getElem?_eq_getElem (hle ▸ hi : i < ys.length),
          List.getElem?_eq_getElem (show i < (List.mapIdx (fun i m => (one (k+1+i),m)) r.images).length by simpa using hi),
          Option.map_some,Option.some.injEq,List.getElem_mapIdx] at h5
        have h6 : (relators (r::rs) (y::ys))[1+i]'(by rw [hlen]; omega) =
            y * ys[i]'(hle ▸ hi) * y⁻¹ * (PC.word ys r.images[i])⁻¹ := by
          simp only [relators]
          rw [List.getElem_cons,dite_eq_right_of_eq_false (eq_false (by omega)),List.getElem_append_left (by rw [hz]; omega)]
          simp [Nat.add_sub_cancel_left]
        rw [h6,h5,hv _ _ (by omega),mul_inv_cancel_right,add_assoc]
      · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hjr)
        have hi : i < (relators rs ys).length := by omega
        have h6 : (relators (r::rs) (y::ys))[1+r.images.length+i]'(by rw [hlen]; omega) = (relators rs ys)[i] := by
          simp only [relators]
          rw [List.getElem_cons,dite_eq_right_of_eq_false (eq_false (by omega)),
            List.getElem_append_right (by rw [hz]; omega)]
          congr 1
          rw [hz]; omega
        rw [h6,relators_of_trel N rs gs ys _ h1 (Nat.succ.inj hl) (by omega) hJ i hi]
        congr 3; omega

/-- Realisierung: Folgen, die alle Konsistenzformen erfüllen, sind Relatorwerte normaler Kozykel. -/
theorem Frame.realize (F : Frame O φ rs xs gs J) (hf : flagOk (withTails one rs gs 0) = true)
    (hc : ∀ p ∈ allConds (withTails one rs gs 0), Same p = true ∧ ev O J t (diff p) = 0) :
    ∃ f : cocycles φ, Normal rs.length xs f ∧ ∀ j < J, tl rs xs f j = t j := by
  obtain ⟨G,_,ι,ys,h⟩ := full_exists F.small _ hf hc
  have hl := Relations.length F.pres.rels
  have hw := withTails_length one rs gs 0 F.len
  have hyl : ys.length = rs.length := (TRel.length h.rel).trans hw
  obtain ⟨p,hp1,hp2⟩ := h.lift F.small (trel_quot rs xs gs 0 F.len F.pres.rels)
  have hcount : (relators rs ys).length = J := by
    rw [← F.count]; exact relators_length _ _ _ (hyl.trans hl.symm)
  have hrel := relators_of_trel J rs gs ys 0 h.rel F.len (by rw [hcount,zero_add]) le_rfl
  have hinj : Function.Injective ι := by
    intro a b hab
    have := h.uniq a.toAdd b.toAdd 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by simpa [PC.word_zero] using hab)
    exact congrArg Multiplicative.ofAdd this.1
  have hflag : ∀ (rs : Code) (gs : List ℕ) (ys : List G) (k : ℕ), TRel O J t ι (withTails one rs gs k) ys →
      gs.length = rs.length → ∀ i (h : i < ys.length) (h' : i < gs.length) a,
      ys[i] * ι (.ofAdd a) = ι (.ofAdd (actA O gs[i] a)) * ys[i] := by
    intro rs
    induction rs with
    | nil => intro gs ys k _ h1 i _ h' _; simp only [List.length_nil] at h1; omega
    | cons r rs ih =>
      intro gs ys k h h1 i h2 h3 a
      cases gs with
      | nil => cases h1
      | cons g gs =>
        cases ys with
        | nil => simp at h2
        | cons y ys =>
          cases i with
          | zero => exact h.2.1 a
          | succ i => exact ih gs ys _ h.1 (Nat.succ.inj h1) i (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h3) a
  obtain ⟨f,h1,h2⟩ := Fifth.realize (φ := φ) F.bounded F.pres p ι hinj (fun g hg => by
      obtain ⟨a,m,hm,rfl⟩ := h.surj g
      rw [map_mul,hp1,MonoidHom.one_apply,one_mul,← PC.word_map,hp2] at hg
      have : m = 0 := F.pres.unique (hw ▸ hm) (Nat.two_pow_pos _) (by rw [hg,PC.word_zero])
      exact ⟨a,by rw [this,PC.word_zero,mul_one]⟩)
    (fun a => hp1 a) ys hp2 (fun i h1 h2 a => by
      rw [hflag rs gs ys 0 h.rel F.len i h1 (by rw [F.len,← hyl]; exact h1) a,F.flags i h2 (by rw [F.len,← hyl]; exact h1)])
    t (fun j hj => by rw [hrel j hj,zero_add])
  exact ⟨f,h1,fun j hj => h2 j (hcount.symm ▸ hj)⟩

end Gruppen2048.Fifth.Sym
