module

public import Gruppen2048.FifthSym
public import Gruppen2048.FifthMove

/-! Relatorwerte, Paare und Ränder im symbolischen Kalkül. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext

/-! ### Zeilen mit freien Relatorwerten -/

def withTails (o : ℕ → Form) : Code → List ℕ → ℕ → List TRow
  | r::rs,g::gs,k => ⟨g,(o k,r.sq),r.images.mapIdx fun i m => (o (k+1+i),m)⟩ ::
      withTails o rs gs (k+1+r.images.length)
  | _,_,_ => []

section General

variable {A : Type} [AddCommGroup A] {G : Type} [Group G]
  {J : ℕ} {t : ℕ → A} {O : Op A} {ι : Multiplicative A →* G}

theorem trel_of_relators (o : ℕ → Form) (v : ℕ → A) (N : ℕ) (ho : ∀ j < N, ev O J t (o j) = v j) :
    ∀ (rs : Code) (gs : List ℕ) (ys : List G) (k : ℕ), Bounded rs →
      ys.length = rs.length → gs.length = rs.length → k + (relators rs ys).length ≤ N →
      (∀ i (h : i < ys.length) (h' : i < gs.length) a, ys[i] * ι (.ofAdd a) = ι (.ofAdd (actA O gs[i] a)) * ys[i]) →
      (∀ j (h : j < (relators rs ys).length), (relators rs ys)[j] = ι (.ofAdd (v (k+j)))) →
      TRel O J t ι (withTails o rs gs k) ys
  | [],[],[],_,_,_,_,_,_,_ => trivial
  | r::rs,g::gs,y::ys,k,hb,hl,hg,hN,hc,hr => by
    have hl' : ys.length = rs.length := Nat.succ.inj hl
    have hi : r.images.length = ys.length := hb.2.1.trans hl'.symm
    have hz : (List.zipWith (fun z m => y * z * y⁻¹ * (PC.word ys m)⁻¹) ys r.images).length =
        r.images.length := by simp [hi]
    have hlen : (relators (r::rs) (y::ys)).length =
        1 + r.images.length + (relators rs ys).length := by
      rw [relators,List.length_cons,List.length_append,hz]; omega
    have conj : ys.map (fun z => y * z * y⁻¹) =
        (r.images.mapIdx fun i m => (o (k+1+i),m)).map (val O J t ι ys) := by
      apply List.ext_getElem
      · simp [hi]
      · intro i h1 h2
        have h3 : i < ys.length := by simpa using h1
        have h4 : i < r.images.length := hi ▸ h3
        have h5 := hr (i+1) (by rw [hlen]; omega)
        simp only [relators,List.getElem_cons_succ] at h5
        rw [List.getElem_append_left (by rw [hz]; exact h4),List.getElem_zipWith,
          mul_inv_eq_iff_eq_mul] at h5
        simp only [List.getElem_map,List.getElem_mapIdx,val]
        rw [h5,ho (k+1+i) (by rw [hlen] at hN; omega),show k+(i+1) = k+1+i by omega]
    refine ⟨trel_of_relators o v N ho rs gs ys _ hb.1 hl' (Nat.succ.inj hg) ?_ ?_ ?_,?_,?_,conj⟩
    · rw [hlen] at hN; omega
    · intro i h h' a
      exact hc (i+1) (Nat.succ_lt_succ h) (Nat.succ_lt_succ h') a
    · intro j h
      have h5 := hr (1+r.images.length+j) (by rw [hlen]; omega)
      have h6 : (relators (r::rs) (y::ys))[1+r.images.length+j]'(by rw [hlen]; omega) =
          (relators rs ys)[j] := by
        simp only [relators]
        rw [List.getElem_cons,dite_eq_right_of_eq_false (eq_false (by omega)),
          List.getElem_append_right (by rw [hz]; omega)]
        congr 1
        rw [hz]; omega
      rw [← h6,h5]
      congr 3
      omega
    · exact hc 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    · have h5 := hr 0 (by rw [hlen]; omega)
      simp only [relators,List.getElem_cons_zero] at h5
      rw [mul_inv_eq_iff_eq_mul,pow_two] at h5
      change y * y = ι (.ofAdd (ev O J t (o k))) * PC.word ys r.sq
      rw [h5,ho k (by rw [hlen] at hN; omega)]
      rfl
  | [],_::_,_,_,_,_,h,_,_,_ => by cases h
  | _::_,[],_,_,_,_,h,_,_,_ => by cases h
  | [],_,_::_,_,_,h,_,_,_,_ => by cases h
  | _::_,_,[],_,_,h,_,_,_,_ => by cases h

/-- Beide Seiten aller Relatoren an gegebenen Paaren. -/
def sides (f : Form × ℕ → Form × ℕ → Form × ℕ) : Code → List (Form × ℕ) →
    List ((Form × ℕ) × (Form × ℕ))
  | r::rs,y::ys => (f y y,seval f ys r.sq) ::
      (List.zipWith (fun z m => (f y z,f (seval f ys m) y)) ys r.images ++ sides f rs ys)
  | _,_ => []

def diff (p : (Form × ℕ) × (Form × ℕ)) : Form := fplus p.1.1 (fneg p.2.1)
def Same (p : (Form × ℕ) × (Form × ℕ)) : Bool := p.1.2 == p.2.2

theorem sides_val (hJ : J ≤ 40) {trs : List TRow} {ys : List G} (h : TRel O J t ι trs ys) :
    ∀ (rs : Code) (els : List (Form × ℕ)),
      relators rs (els.map (val O J t ι ys)) =
        (sides (smul trs) rs els).map fun p => val O J t ι ys p.1 * (val O J t ι ys p.2)⁻¹
  | [],_ => by simp [relators,sides]
  | _::_,[] => by simp [relators,sides]
  | r::rs,y::els => by
    have hm := smul_val hJ trs ys h
    simp only [List.map_cons,relators,sides,List.map_append,sides_val hJ h rs els,hm,
      seval_val ys hm,List.zipWith_map_left,List.map_zipWith,pow_two]
    congr 4
    funext z m
    simp only [mul_inv_rev,mul_assoc]

theorem diff_val (ys : List G) (p : (Form × ℕ) × (Form × ℕ)) (h : Same p = true) :
    val O J t ι ys p.1 * (val O J t ι ys p.2)⁻¹ = ι (.ofAdd (ev O J t (diff p))) := by
  have h' : p.1.2 = p.2.2 := by simpa [Same] using h
  rw [diff,ev_plus,ev_neg]
  simp only [val,h',mul_inv_rev,ofAdd_add,ofAdd_neg,map_mul,map_inv]
  group

/-- Assoziativität auf Erzeugertripeln. -/
def triples (f : Form × ℕ → Form × ℕ → Form × ℕ) (n : ℕ) : List ((Form × ℕ) × (Form × ℕ)) :=
  let g : List (Form × ℕ) := (List.range n).map fun i => (((0,0),0),2^i)
  g.flatMap fun a => g.flatMap fun b => let ab := f a b
    g.map fun c => (f ab c,f a (f b c))

theorem triples_zero (hJ : J ≤ 40) {trs : List TRow} {ys : List G} (h : TRel O J t ι trs ys)
    (hι : Function.Injective ι) (n : ℕ) {p} (hp : p ∈ triples (smul trs) n) (hs : Same p = true) :
    ev O J t (diff p) = 0 := by
  have hm := smul_val hJ trs ys h
  simp only [triples,List.mem_flatMap,List.mem_map] at hp
  obtain ⟨a,-,b,-,c,-,rfl⟩ := hp
  have h1 := diff_val (O := O) (J := J) (t := t) (ι := ι) ys _ hs
  rw [hm,hm,hm,hm,mul_assoc (val O J t ι ys a),mul_inv_cancel] at h1
  have h2 := hι (h1.symm.trans (map_one ι).symm)
  exact congrArg Multiplicative.toAdd h2

end General

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}

/-! ### Rechenrahmen -/

variable {O : Op A}

/-- Wirkung auf dem Kern in Schaltern je Erzeuger. -/
def Flags (O : Op A) (φ : Q →* AddAut A) (xs : List Q) (gs : List ℕ) : Prop :=
  ∀ i (h : i < xs.length) (h' : i < gs.length) (a : A), φ xs[i] a = actA O gs[i] a

structure Frame (O : Op A) (φ : Q →* AddAut A) (rs : Code) (xs : List Q) (gs : List ℕ) (J : ℕ) :
    Prop where
  bounded : Bounded rs
  pres : PC.Presents rs xs
  len : gs.length = rs.length
  flags : Flags O φ xs gs
  small : J ≤ 40
  count : (relators rs xs).length = J

variable {rs : Code} {xs : List Q} {gs : List ℕ} {J : ℕ}

theorem sec_act (f : cocycles φ) (hg : Flags O φ xs gs) (i : ℕ) (h : i < (xs.map (sec f)).length)
    (h' : i < gs.length) (a : A) :
    (xs.map (sec f))[i] * incHom f (.ofAdd a) = incHom f (.ofAdd (actA O gs[i] a)) * (xs.map (sec f))[i] := by
  rw [List.getElem_map]
  have := sec_inc f 0 (xs[i]'(by simpa using h)) a
  rw [hg i (by simpa using h) h'] at this
  exact this

theorem Frame.relators_one (F : Frame O φ rs xs gs J) : ∀ w ∈ relators rs xs, w = 1 :=
  (relations_iff rs xs F.bounded (Relations.length F.pres.rels)).mp F.pres.rels

theorem Frame.trel (F : Frame O φ rs xs gs J) (f : cocycles φ) :
    TRel O J (tl rs xs f) (incHom f) (withTails one rs gs 0) (xs.map (sec f)) := by
  have hl := Relations.length F.pres.rels
  have hc : (relators rs (xs.map (sec f))).length = J := by
    rw [← F.count]; exact relators_length _ _ _ (by simp)
  refine trel_of_relators one _ J (fun j hj => ev_one O J _ j hj) rs gs _ 0 F.bounded (by simpa using hl)
    F.len (by rw [hc,zero_add]) (fun i h h' a => sec_act f F.flags i h h' a) ?_
  intro j hj
  have := relator_inc rs f (xs.map fun x => (0,x)) (by rw [snd_list]; exact F.relators_one) j
    (by rw [sec_list]; exact hj)
  simp only [sec_list] at this
  rw [zero_add]
  exact this

/-- Konsistenzgleichungen. -/
theorem Frame.consistent (F : Frame O φ rs xs gs J) (f : cocycles φ) (n : ℕ) {p}
    (hp : p ∈ triples (smul (withTails one rs gs 0)) n) (hs : Same p = true) :
    ev O J (tl rs xs f) (diff p) = 0 := triples_zero F.small (F.trel f) (incHom_injective f) n hp hs

/-- Formen an vorgegebenen Paaren und ihre Auswertung. -/
def forms (trs : List TRow) (rs : Code) (els : List (Form × ℕ)) : List Form :=
  (sides (smul trs) rs els).map diff
def listVal (O : Op A) (J : ℕ) (t : ℕ → A) (l : List Form) (j : ℕ) : A := (l[j]?.map (ev O J t)).getD 0

theorem relators_forms (hJ : J ≤ 40) {G : Type} [Group G] {t : ℕ → A} {ι : Multiplicative A →* G}
    {trs : List TRow} {ys : List G} (h : TRel O J t ι trs ys) (rs : Code) (els : List (Form × ℕ))
    (hs : ∀ p ∈ sides (smul trs) rs els, Same p = true) :
    relators rs (els.map (val O J t ι ys)) =
      (forms trs rs els).map fun D => ι (.ofAdd (ev O J t D)) := by
  rw [sides_val hJ h,forms,List.map_map]
  exact List.map_congr_left fun p hp => diff_val ys p (hs p hp)

/-- Wirkung eines Paares auf den Relatorwerten eines normalen Kozykels. -/
theorem Frame.move (F : Frame O φ rs xs gs J) {f : cocycles φ} (hf : Normal rs.length xs f)
    (g : pairs φ) (ns : List ℕ) (hn : ∀ m ∈ ns, m < 2^rs.length)
    (hg : xs.map g.val.1.symm = ns.map (PC.word xs))
    (hs : ∀ p ∈ sides (smul (withTails one rs gs 0)) rs (ns.map fun m => (((0,0),0),m)), Same p = true)
    (j : ℕ) :
    tl rs xs (g • f) j = g.val.2 (listVal O J (tl rs xs f)
      (forms (withTails one rs gs 0) rs (ns.map fun m => (((0,0),0),m))) j) := by
  have h1 : xs.map (sec (g • f)) = ((xs.map g.val.1.symm).map (sec f)).map (pairHom g f) := by
    rw [List.map_map,List.map_map]
    refine List.map_congr_left fun x _ => ?_
    refine Ext.ext ?_ ?_
    · exact (map_zero g.val.2).symm
    · exact (g.val.1.apply_symm_apply x).symm
  have h2 : (xs.map g.val.1.symm).map (sec f) =
      (ns.map fun m => (((0,0),0),m)).map (val O J (tl rs xs f) (incHom f) (xs.map (sec f))) := by
    rw [hg,List.map_map,List.map_map]
    refine List.map_congr_left fun m hm => ?_
    simp only [Function.comp_apply,val,ev_zero,ofAdd_zero,map_one,one_mul]
    exact hf m (hn m hm)
  rw [tl,tlc,sec_list,h1,relators_map,h2,relators_forms F.small (F.trel f) rs _ hs,List.map_map,listVal]
  simp only [List.getElem?_map]
  cases (forms (withTails one rs gs 0) rs (ns.map fun m => (((0,0),0),m)))[j]? with
  | none => simp
  | some D => rfl

/-- Relatorwerte eines Randes. -/
theorem Frame.edge (F : Frame O φ rs xs gs J) (hsm : rs.length ≤ 40) (c : Q → A) (hc : c 1 = 0)
    (hs : ∀ p ∈ sides (smul (withTails (fun _ => ((0,0),0)) rs gs 0)) rs
      ((List.range rs.length).map fun i => (one i,2^i)), Same p = true) (j : ℕ) :
    tl rs xs (⟨edge φ c,edge_mem φ hc⟩ : cocycles φ) j =
      listVal O rs.length (fun i => (xs[i]?.map c).getD 0)
        (forms (withTails (fun _ => ((0,0),0)) rs gs 0) rs
          ((List.range rs.length).map fun i => (one i,2^i))) j := by
  have hl := Relations.length F.pres.rels
  let σ : Q →* Ext (0 : cocycles φ) := {
    toFun := sec 0
    map_one' := rfl
    map_mul' x y := by refine Ext.ext ?_ rfl; simp [sec] }
  have hR : relators rs (xs.map (sec (0 : cocycles φ))) = (relators rs xs).map σ :=
    relators_map σ rs xs
  have ht : TRel O rs.length (fun i => (xs[i]?.map c).getD 0) (incHom (0 : cocycles φ))
      (withTails (fun _ => ((0,0),0)) rs gs 0) (xs.map (sec 0)) := by
    refine trel_of_relators _ (fun _ => 0) J (fun j _ => ev_zero _ _ _) rs gs _ 0 F.bounded
      (by simpa using hl) F.len ?_ (fun i h h' a => sec_act 0 F.flags i h h' a) ?_
    · rw [hR,List.length_map,F.count,zero_add]
    · intro j hj
      simp only [hR,List.getElem_map]
      rw [F.relators_one _ (List.getElem_mem _),map_one,ofAdd_zero,map_one]
  let f : cocycles φ := 0 + ⟨Fifth.edge φ c,edge_mem φ hc⟩
  have hf : (⟨Fifth.edge φ c,edge_mem φ hc⟩ : cocycles φ) = f := (zero_add _).symm
  have h1 : (xs.map (sec f)).map (shiftHom 0 c hc) =
      ((List.range rs.length).map fun i => (one i,2^i)).map
        (val O rs.length (fun i => (xs[i]?.map c).getD 0) (incHom (0 : cocycles φ)) (xs.map (sec 0))) := by
    rw [List.map_map,List.map_map]
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have h3 : i < xs.length := by simpa using h1
    simp only [List.getElem_map,List.getElem_range,Function.comp_apply,val]
    rw [ev_one _ _ _ _ (hl ▸ h3),PC.word_single _ i (by simpa using h3)]
    refine Ext.ext ?_ ?_
    · simp [shiftHom,sec,incHom,inc,h3]
    · simp [shiftHom,sec,incHom,inc]
  have h2 := relators_map (shiftHom 0 c hc) rs (xs.map (sec f))
  rw [h1,relators_forms hsm ht rs _ hs] at h2
  have h3 := relator_inc rs f (xs.map fun x => (0,x)) (by rw [snd_list]; exact F.relators_one) 
  simp only [sec_list] at h3
  rw [hf]
  have hlen := congrArg List.length h2
  simp only [List.length_map] at hlen
  rw [listVal]
  by_cases hj : j < (relators rs (xs.map (sec f))).length
  · have h4 := congrArg (fun l => l[j]?) h2
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen ▸ hj),Option.map_some,Option.some.injEq] at h4 ⊢
    rw [h3 j hj] at h4
    have h5 := congrArg Ext.a h4
    simp only [incHom,shiftHom,inc,MonoidHom.coe_mk,OneHom.coe_mk,hc,add_zero,toAdd_ofAdd] at h5
    exact h5.symm
  · rw [tl,tlc,sec_list,List.getElem?_eq_none (not_lt.mp hj),
      List.getElem?_eq_none (hlen ▸ not_lt.mp hj)]
    rfl

end Gruppen2048.Fifth.Sym
