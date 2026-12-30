module

public import Gruppen2048.FifthEval

/-! Wirkung der verträglichen Paare und Ränder in Relatorwerten, berechnet aus dem Pc-Code. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Ext

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}

/-- Verschieben des Schnitts um c. -/
def shiftHom (f : cocycles φ) (c : Q → A) (hc : c 1 = 0) :
    Ext (f + ⟨edge φ c,edge_mem φ hc⟩) →* Ext f where
  toFun u := ⟨u.a + c u.x,u.x⟩
  map_one' := by refine Ext.ext ?_ rfl; simp [hc]
  map_mul' u v := by
    refine Ext.ext ?_ rfl
    simp only [mul_a,mul_x,AddSubgroup.coe_add,Pi.add_apply,edge,map_add]
    abel

theorem shiftHom_injective (f : cocycles φ) (c : Q → A) (hc : c 1 = 0) :
    Function.Injective (shiftHom f c hc) := by
  intro u v h
  have hx : u.x = v.x := congrArg (fun w : Ext f => w.x) h
  have ha : u.a + c u.x = v.a + c v.x := congrArg (fun w : Ext f => w.a) h
  rw [hx] at ha
  exact Ext.ext (add_right_cancel ha) hx

/-- Der Schnitt ist auf allen Normalwörtern multiplikativ. -/
def Normal (n : ℕ) (xs : List Q) (f : cocycles φ) : Prop :=
  ∀ m < 2^n, sec f (PC.word xs m) = PC.word (xs.map (sec f)) m

theorem word_sec_x (f : cocycles φ) (xs : List Q) (m : ℕ) :
    (PC.word (xs.map (sec f)) m).x = PC.word xs m := by
  have := PC.word_map (proj f) (xs.map (sec f)) m
  rw [List.map_map] at this
  exact this.symm.trans (congrArg (fun l => PC.word l m) (List.map_id xs))

theorem exists_normal {rs : Code} {xs : List Q} (hp : PC.Presents rs xs) (f : cocycles φ) :
    ∃ f' : cocycles φ, (QuotientAddGroup.mk f' : Classes φ) = QuotientAddGroup.mk f ∧
      Normal rs.length xs f' := by
  have hl := Relations.length hp.rels
  let c (x : Q) : A := (PC.word (xs.map (sec f)) (hp.indexEquiv.symm x).val).a
  have hi (m : ℕ) (hm : m < 2^rs.length) : c (PC.word xs m) = (PC.word (xs.map (sec f)) m).a := by
    have : hp.indexEquiv.symm (PC.word xs m) = ⟨m,hm⟩ := by
      rw [Equiv.symm_apply_eq,PC.Presents.indexEquiv_apply]
    simp only [c,this]
  have hc : c 1 = 0 := by
    have := hi 0 (Nat.two_pow_pos _)
    rw [PC.word_zero,PC.word_zero] at this
    exact this
  refine ⟨f + ⟨edge φ c,edge_mem φ hc⟩,?_,?_⟩
  · rw [QuotientAddGroup.eq]
    have : -(f + ⟨edge φ c,edge_mem φ hc⟩) + f = -(⟨edge φ c,edge_mem φ hc⟩ : cocycles φ) := by abel
    rw [this]
    exact neg_mem ⟨c,hc,rfl⟩
  · intro m hm
    apply shiftHom_injective f c hc
    rw [← PC.word_map]
    have hxs : (xs.map (sec (f + ⟨edge φ c,edge_mem φ hc⟩))).map (shiftHom f c hc) = xs.map (sec f) := by
      rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have h3 : i < xs.length := by simpa using h1
      have h4 := hi (2^i) (Nat.pow_lt_pow_right one_lt_two (hl ▸ h3))
      rw [PC.word_single xs i h3,PC.word_single (xs.map (sec f)) i (by simpa using h3)] at h4
      simp only [List.getElem_map] at h4 ⊢
      refine Ext.ext ?_ rfl
      change 0 + c xs[i] = 0
      rw [zero_add,h4]; rfl
    rw [hxs]
    refine Ext.ext ?_ (word_sec_x f xs m).symm
    change 0 + c (PC.word xs m) = _
    rw [zero_add,hi m hm]

/-! ### Rechenrahmen -/

variable [Coef A]

/-- Wirkung auf dem Kern in Schaltern je Erzeuger. -/
def Flags (φ : Q →* AddAut A) (xs : List Q) (gs : List (Bool × Bool)) : Prop :=
  ∀ i (h : i < xs.length) (h' : i < gs.length) (a : A), φ xs[i] a = actA gs[i] a

structure Frame (φ : Q →* AddAut A) (rs : Code) (xs : List Q) (gs : List (Bool × Bool)) (J : ℕ) :
    Prop where
  bounded : Bounded rs
  pres : PC.Presents rs xs
  len : gs.length = rs.length
  flags : Flags φ xs gs
  count : (relators rs xs).length = J

variable {rs : Code} {xs : List Q} {gs : List (Bool × Bool)} {J : ℕ}

theorem sec_act (f : cocycles φ) (hg : Flags φ xs gs) (i : ℕ) (h : i < (xs.map (sec f)).length)
    (h' : i < gs.length) (a : A) :
    (xs.map (sec f))[i] * incHom f (.ofAdd a) = incHom f (.ofAdd (actA gs[i] a)) * (xs.map (sec f))[i] := by
  rw [List.getElem_map]
  have := sec_inc f 0 (xs[i]'(by simpa using h)) a
  rw [hg i (by simpa using h) h'] at this
  exact this

theorem Frame.relators_one (F : Frame φ rs xs gs J) : ∀ w ∈ relators rs xs, w = 1 :=
  (relations_iff rs xs F.bounded (Relations.length F.pres.rels)).mp F.pres.rels

theorem Frame.trel (F : Frame φ rs xs gs J) (f : cocycles φ) :
    TRel J (tl rs xs f) (incHom f) (withTails one rs gs 0) (xs.map (sec f)) := by
  have hl := Relations.length F.pres.rels
  have hc : (relators rs (xs.map (sec f))).length = J := by
    rw [← F.count]; exact relators_length _ _ _ (by simp)
  refine trel_of_relators one _ J (fun j hj => ev_one J _ j hj) rs gs _ 0 F.bounded (by simpa using hl)
    F.len (by rw [hc,zero_add]) (fun i h h' a => sec_act f F.flags i h h' a) ?_
  intro j hj
  have := relator_inc rs f (xs.map fun x => (0,x)) (by rw [snd_list]; exact F.relators_one) j
    (by rw [sec_list]; exact hj)
  simp only [sec_list] at this
  rw [zero_add]
  exact this

/-- Konsistenzgleichungen. -/
theorem Frame.consistent (F : Frame φ rs xs gs J) (f : cocycles φ) (n : ℕ) {p}
    (hp : p ∈ triples (smul (withTails one rs gs 0)) n) (hs : Same p = true) :
    ev J (tl rs xs f) (diff p) = 0 := triples_zero (F.trel f) (incHom_injective f) n hp hs

/-- Formen an vorgegebenen Paaren und ihre Auswertung. -/
def forms (trs : List TRow) (rs : Code) (els : List (Form × ℕ)) : List Form :=
  (sides (smul trs) rs els).map diff
def listVal (J : ℕ) (t : ℕ → A) (l : List Form) (j : ℕ) : A := (l[j]?.map (ev J t)).getD 0

theorem relators_forms {G : Type} [Group G] {t : ℕ → A} {ι : Multiplicative A →* G}
    {trs : List TRow} {ys : List G} (h : TRel J t ι trs ys) (rs : Code) (els : List (Form × ℕ))
    (hs : ∀ p ∈ sides (smul trs) rs els, Same p = true) :
    relators rs (els.map (val J t ι ys)) =
      (forms trs rs els).map fun D => ι (.ofAdd (ev J t D)) := by
  rw [sides_val h,forms,List.map_map]
  exact List.map_congr_left fun p hp => diff_val ys p (hs p hp)

/-- Der Isomorphismus zu einem verträglichen Paar. -/
def pairHom (g : pairs φ) (f : cocycles φ) : Ext f →* Ext (g • f) where
  toFun u := ⟨g.val.2 u.a,g.val.1 u.x⟩
  map_one' := by refine Ext.ext ?_ ?_ <;> simp
  map_mul' u v := by
    refine Ext.ext ?_ (map_mul g.val.1 _ _)
    simp only [mul_a,mul_x,map_add,pair_eq,move_val,MulEquiv.symm_apply_apply]

/-- Wirkung eines Paares auf den Relatorwerten eines normalen Kozykels. -/
theorem Frame.move (F : Frame φ rs xs gs J) {f : cocycles φ} (hf : Normal rs.length xs f)
    (g : pairs φ) (ns : List ℕ) (hn : ∀ m ∈ ns, m < 2^rs.length)
    (hg : xs.map g.val.1.symm = ns.map (PC.word xs))
    (hs : ∀ p ∈ sides (smul (withTails one rs gs 0)) rs (ns.map fun m => (((0,0),0),m)), Same p = true)
    (j : ℕ) :
    tl rs xs (g • f) j = g.val.2 (listVal J (tl rs xs f)
      (forms (withTails one rs gs 0) rs (ns.map fun m => (((0,0),0),m))) j) := by
  have h1 : xs.map (sec (g • f)) = ((xs.map g.val.1.symm).map (sec f)).map (pairHom g f) := by
    rw [List.map_map,List.map_map]
    refine List.map_congr_left fun x _ => ?_
    refine Ext.ext ?_ ?_
    · exact (map_zero g.val.2).symm
    · exact (g.val.1.apply_symm_apply x).symm
  have h2 : (xs.map g.val.1.symm).map (sec f) =
      (ns.map fun m => (((0,0),0),m)).map (val J (tl rs xs f) (incHom f) (xs.map (sec f))) := by
    rw [hg,List.map_map,List.map_map]
    refine List.map_congr_left fun m hm => ?_
    simp only [Function.comp_apply,val,ev_zero,ofAdd_zero,map_one,one_mul]
    exact hf m (hn m hm)
  rw [tl,tlc,sec_list,h1,relators_map,h2,relators_forms (F.trel f) rs _ hs,List.map_map,listVal]
  simp only [List.getElem?_map]
  cases (forms (withTails one rs gs 0) rs (ns.map fun m => (((0,0),0),m)))[j]? with
  | none => simp
  | some D => rfl

/-- Relatorwerte eines Randes. -/
theorem Frame.edge (F : Frame φ rs xs gs J) (c : Q → A) (hc : c 1 = 0)
    (hs : ∀ p ∈ sides (smul (withTails (fun _ => ((0,0),0)) rs gs 0)) rs
      ((List.range rs.length).map fun i => (one i,2^i)), Same p = true) (j : ℕ) :
    tl rs xs (⟨edge φ c,edge_mem φ hc⟩ : cocycles φ) j =
      listVal rs.length (fun i => (xs[i]?.map c).getD 0)
        (forms (withTails (fun _ => ((0,0),0)) rs gs 0) rs
          ((List.range rs.length).map fun i => (one i,2^i))) j := by
  have hl := Relations.length F.pres.rels
  let σ : Q →* Ext (0 : cocycles φ) := {
    toFun := sec 0
    map_one' := rfl
    map_mul' x y := by refine Ext.ext ?_ rfl; simp [sec] }
  have hR : relators rs (xs.map (sec (0 : cocycles φ))) = (relators rs xs).map σ :=
    relators_map σ rs xs
  have ht : TRel rs.length (fun i => (xs[i]?.map c).getD 0) (incHom (0 : cocycles φ))
      (withTails (fun _ => ((0,0),0)) rs gs 0) (xs.map (sec 0)) := by
    refine trel_of_relators _ (fun _ => 0) J (fun j _ => ev_zero _ _) rs gs _ 0 F.bounded
      (by simpa using hl) F.len ?_ (fun i h h' a => sec_act 0 F.flags i h h' a) ?_
    · rw [hR,List.length_map,F.count,zero_add]
    · intro j hj
      simp only [hR,List.getElem_map]
      rw [F.relators_one _ (List.getElem_mem _),map_one,ofAdd_zero,map_one]
  let f : cocycles φ := 0 + ⟨Fifth.edge φ c,edge_mem φ hc⟩
  have hf : (⟨Fifth.edge φ c,edge_mem φ hc⟩ : cocycles φ) = f := (zero_add _).symm
  have h1 : (xs.map (sec f)).map (shiftHom 0 c hc) =
      ((List.range rs.length).map fun i => (one i,2^i)).map
        (val rs.length (fun i => (xs[i]?.map c).getD 0) (incHom (0 : cocycles φ)) (xs.map (sec 0))) := by
    rw [List.map_map,List.map_map]
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have h3 : i < xs.length := by simpa using h1
    simp only [List.getElem_map,List.getElem_range,Function.comp_apply,val]
    rw [ev_one _ _ _ (hl ▸ h3),PC.word_single _ i (by simpa using h3)]
    refine Ext.ext ?_ ?_
    · simp [shiftHom,sec,incHom,inc,h3]
    · simp [shiftHom,sec,incHom,inc]
  have h2 := relators_map (shiftHom 0 c hc) rs (xs.map (sec f))
  rw [h1,relators_forms ht rs _ hs] at h2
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

end Gruppen2048.Fifth
