module

public import Gruppen2048.FifthSmul

/-! Relatorwerte der Erweiterungen Ext f als Formen: Konsistenzgleichungen, Additivität,
Wirkung der Paare und Ränder, alles berechenbar aus dem Pc-Code. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Ext

/-! ### Zeilen mit freien Relatorwerten -/

def withTails (o : ℕ → Form) : Code → List (Bool × Bool) → ℕ → List TRow
  | r::rs,g::gs,k => ⟨g,(o k,r.sq),r.images.mapIdx fun i m => (o (k+1+i),m)⟩ ::
      withTails o rs gs (k+1+r.images.length)
  | _,_,_ => []

section General

variable {A : Type} [AddCommGroup A] [Coef A] {G : Type} [Group G]
  {J : ℕ} {t : ℕ → A} {ι : Multiplicative A →* G}

theorem trel_of_relators (o : ℕ → Form) (v : ℕ → A) (N : ℕ) (ho : ∀ j < N, ev J t (o j) = v j) :
    ∀ (rs : Code) (gs : List (Bool × Bool)) (ys : List G) (k : ℕ), Bounded rs →
      ys.length = rs.length → gs.length = rs.length → k + (relators rs ys).length ≤ N →
      (∀ i (h : i < ys.length) (h' : i < gs.length) a, ys[i] * ι (.ofAdd a) = ι (.ofAdd (actA gs[i] a)) * ys[i]) →
      (∀ j (h : j < (relators rs ys).length), (relators rs ys)[j] = ι (.ofAdd (v (k+j)))) →
      TRel J t ι (withTails o rs gs k) ys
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
        (r.images.mapIdx fun i m => (o (k+1+i),m)).map (val J t ι ys) := by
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
      change y * y = ι (.ofAdd (ev J t (o k))) * PC.word ys r.sq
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

theorem sides_val {trs : List TRow} {ys : List G} (h : TRel J t ι trs ys) :
    ∀ (rs : Code) (els : List (Form × ℕ)),
      relators rs (els.map (val J t ι ys)) =
        (sides (smul trs) rs els).map fun p => val J t ι ys p.1 * (val J t ι ys p.2)⁻¹
  | [],_ => by simp [relators,sides]
  | _::_,[] => by simp [relators,sides]
  | r::rs,y::els => by
    have hm := smul_val trs ys h
    simp only [List.map_cons,relators,sides,List.map_append,sides_val h rs els,hm,
      seval_val ys hm,List.zipWith_map_left,List.map_zipWith,pow_two]
    congr 4
    funext z m
    simp only [mul_inv_rev,mul_assoc]

theorem diff_val (ys : List G) (p : (Form × ℕ) × (Form × ℕ)) (h : Same p = true) :
    val J t ι ys p.1 * (val J t ι ys p.2)⁻¹ = ι (.ofAdd (ev J t (diff p))) := by
  have h' : p.1.2 = p.2.2 := by simpa [Same] using h
  rw [diff,ev_plus,ev_neg]
  simp only [val,h',mul_inv_rev,ofAdd_add,ofAdd_neg,map_mul,map_inv]
  group

/-- Assoziativität auf Erzeugertripeln. -/
def triples (f : Form × ℕ → Form × ℕ → Form × ℕ) (n : ℕ) : List ((Form × ℕ) × (Form × ℕ)) :=
  let g : List (Form × ℕ) := (List.range n).map fun i => (((0,0),0),2^i)
  g.flatMap fun a => g.flatMap fun b => let ab := f a b
    g.map fun c => (f ab c,f a (f b c))

theorem triples_zero {trs : List TRow} {ys : List G} (h : TRel J t ι trs ys)
    (hι : Function.Injective ι) (n : ℕ) {p} (hp : p ∈ triples (smul trs) n) (hs : Same p = true) :
    ev J t (diff p) = 0 := by
  have hm := smul_val trs ys h
  simp only [triples,List.mem_flatMap,List.mem_map] at hp
  obtain ⟨a,-,b,-,c,-,rfl⟩ := hp
  have h1 := diff_val (J := J) (t := t) (ι := ι) ys _ hs
  rw [hm,hm,hm,hm,mul_assoc (val J t ι ys a),mul_inv_cancel] at h1
  have h2 := hι (h1.symm.trans (map_one ι).symm)
  exact congrArg Multiplicative.toAdd h2

end General

/-! ### Die Erweiterungen Ext f -/

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}

def incHom (f : cocycles φ) : Multiplicative A →* Ext f where
  toFun a := inc f a.toAdd
  map_one' := rfl
  map_mul' a b := by
    refine Ext.ext ?_ (by simp [inc])
    simp [inc,f.property.1]

theorem incHom_injective (f : cocycles φ) : Function.Injective (incHom f) :=
  fun _ _ h => congrArg Ext.a h

theorem sec_inc (f : cocycles φ) (c : A) (x : Q) (a : A) :
    (⟨c,x⟩ : Ext f) * incHom f (.ofAdd a) = incHom f (.ofAdd (φ x a)) * ⟨c,x⟩ := by
  refine Ext.ext ?_ (by simp [incHom,inc])
  simp [incHom,inc,f.property.1,f.property.2.1,add_comm]

/-- Relatorwerte bei beliebigen Hebungen c und Bildern q. -/
def tlc (rs : Code) (f : cocycles φ) (l : List (A × Q)) (j : ℕ) : A :=
  ((relators rs (l.map fun p => (⟨p.1,p.2⟩ : Ext f)))[j]?.map Ext.a).getD 0

/-- Relatorwerte des Kozykels f. -/
def tl (rs : Code) (xs : List Q) (f : cocycles φ) (j : ℕ) : A :=
  tlc rs f (xs.map fun x => (0,x)) j

theorem relators_length {G H : Type} [Group G] [Group H] : ∀ (rs : Code) (xs : List G) (ys : List H),
    xs.length = ys.length → (relators rs xs).length = (relators rs ys).length
  | [],_,_,_ => by simp [relators]
  | _::_,[],[],_ => rfl
  | r::rs,x::xs,y::ys,h => by
    have h' := Nat.succ.inj h
    simp only [relators,List.length_cons,List.length_append,List.length_zipWith,h',
      relators_length rs xs ys h']
  | _::_,[],_::_,h => by cases h
  | _::_,_::_,[],h => by cases h

/-- Relatoren, die in Q trivial sind, liegen im Kern. -/
theorem relator_inc (rs : Code) (f : cocycles φ) (l : List (A × Q))
    (h : ∀ w ∈ relators rs (l.map Prod.snd), w = 1) (j : ℕ)
    (hj : j < (relators rs (l.map fun p => (⟨p.1,p.2⟩ : Ext f))).length) :
    (relators rs (l.map fun p => (⟨p.1,p.2⟩ : Ext f)))[j] = incHom f (.ofAdd (tlc rs f l j)) := by
  refine Ext.ext ?_ ?_
  · simp [incHom,inc,tlc,List.getElem?_eq_getElem hj]
  · have h1 := relators_map (proj f) rs (l.map fun p => (⟨p.1,p.2⟩ : Ext f))
    have h2 : (l.map fun p => (⟨p.1,p.2⟩ : Ext f)).map (proj f) = l.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [h2] at h1
    refine h _ ?_
    rw [h1]
    exact List.mem_map_of_mem (List.getElem_mem hj)

theorem tlc_add (rs : Code) (f g : cocycles φ) (l : List ((A × A) × Q)) (j : ℕ) :
    tlc rs (f+g) (l.map fun p => (p.1.1+p.1.2,p.2)) j =
      tlc rs f (l.map fun p => (p.1.1,p.2)) j + tlc rs g (l.map fun p => (p.1.2,p.2)) j := by
  let q : Fin l.length → Q := fun i => l[i].2
  have key (h : cocycles φ) (c : A × A → A) :
      relators rs ((l.map fun p => (c p.1,p.2)).map fun p => (⟨p.1,p.2⟩ : Ext h)) =
        (relators rs (frees l)).map (word h (fun i => c l[i].1) q) := by
    rw [← relators_map]
    congr 1
    rw [word,frees_map,List.map_map]
    exact (List.ofFn_getElem_eq_map l _).symm
  simp only [tlc]
  rw [key (f+g) (fun p => p.1+p.2),key f Prod.fst,key g Prod.snd]
  simp only [List.getElem?_map]
  cases (relators rs (frees l))[j]? with
  | none => simp
  | some w =>
    have := word_add f g (fun i => l[i].1.1) (fun i => l[i].1.2) q w
    have e : ((fun i : Fin l.length => l[i].1.1) + fun i => l[i].1.2) =
        fun i => l[i].1.1 + l[i].1.2 := rfl
    rw [e] at this
    simpa using this

theorem tl_add (rs : Code) (xs : List Q) (f g : cocycles φ) :
    tl rs xs (f+g) = tl rs xs f + tl rs xs g := by
  funext j
  have := tlc_add rs f g (xs.map fun x => ((0,0),x)) j
  simpa [tl,List.map_map,Function.comp_def] using this

theorem sec_list (f : cocycles φ) (xs : List Q) :
    (xs.map fun x => ((0 : A),x)).map (fun p => (⟨p.1,p.2⟩ : Ext f)) = xs.map (sec f) := by
  rw [List.map_map]; rfl

theorem snd_list (xs : List Q) : (xs.map fun x => ((0 : A),x)).map Prod.snd = xs := by
  rw [List.map_map]; exact List.map_id xs

/-- Verschwinden alle Relatorwerte, so ist f ein Rand. -/
theorem edge_of_tl {rs : Code} {xs : List Q} (hb : Bounded rs) (hp : PC.Presents rs xs)
    (f : cocycles φ) (h : ∀ j, tl rs xs f j = 0) : f ∈ edges φ := by
  have hl := Relations.length hp.rels
  refine edge_of_relations hp f ⟨xs.map (sec f),by simp [List.map_map,Function.comp_def,sec],?_⟩
  rw [relations_iff rs _ hb (by simpa using hl)]
  intro w hw
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hw
  have h1 := relator_inc rs f (xs.map fun x => (0,x))
    (by rw [snd_list]; exact (relations_iff rs xs hb hl).mp hp.rels) j (by rw [sec_list]; exact hj)
  have h2 : tlc rs f (xs.map fun x => (0,x)) j = 0 := h j
  rw [h2,ofAdd_zero,map_one] at h1
  simpa only [sec_list] using h1

end Gruppen2048.Fifth
