module

public import Gruppen2048.ChainDuoModel
public import Gruppen2048.ChainKernPiece

/-! # Eine Zelle vollständig: Klassen der Codes zu (y,c) = Bahnen der Masken -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC Gruppen2048.PC.Mark
open Gruppen2048.Flat.Mask (Word act edge Orbits)
open Gruppen2048.Flat.L (D)

/-- Geprüfte Daten zu (y,c). -/
structure Piece (y : Typ) (c : Bits) where
  bs : List ℕ
  pv : List ℕ
  m : ℕ
  gens : List Gen
  gs : List Word
  lv : List (ℕ × List (List ℕ))
  ls : List (List ℕ)
  bounded : Bounded (rowR y c :: rowsU y c)
  basis : Basis (rowsU y c) bs pv
  len : bs.length = m+1
  ok : ∀ g ∈ gens, g.ok (rowR y c) (rowsU y c) bs m = true
  words : ∀ g ∈ gens, g.word = [] ∨ g.word ∈ gs
  words' : ∀ w ∈ gs, ∃ g ∈ gens, g.word = w
  auto : autoOK y c gens lv = true
  top : pv[m]? = some 25
  low : ∀ b ∈ bs, b.testBit 29 = false ∧ b.testBit 32 = false ∧ b.testBit 34 = false
  span : Mod.spanOK y c ls = true

/-- Das Wachstum liest man an Stelle 29 der Maske ab. -/
theorem rise_iff {Q : Type} [Group Q] {a : Base Q} {s : Std Q a.c} {y : Typ} {c : Bits} (k : Chart s y c)
    {f : Frame s 4 4 (tabS y c) (tabP y c)} {S : Site a (rowR y c) (rowsU y c)} (hS : S.x :: S.us.map Subtype.val = f.list 0 4)
    {j : Q → Q → F} (l : a.Law j) {b : ℕ} (h : Tag l.restr (rowsU y c) S.us b) (h1 : b.testBit 29 = false) (h2 : b.testBit 32 = false) (h3' : b.testBit 34 = false) :
    Rise a j 2 ↔ b.testBit 25 = true := by
  obtain ⟨ws,hw,hm⟩ := h
  have hu : S.us.map Subtype.val = [f.x 1,f.x 2,f.x 3,f.w 0,f.w 1,f.w 2,f.w 3,s.t] := (List.cons.inj hS).2
  have hl : ws.length = 8 := by
    have := congrArg List.length hm
    have h' := congrArg List.length hu
    simp only [List.length_map,List.length_cons,List.length_nil] at this h'
    omega
  match ws, hl with
  | [v1,v2,v3,W0,W1,W2,W3,T], _ =>
    have r4 : Relations (liftCode (rowsPhi 5) (b >>> 21)) ([W0,W1,W2,W3,T] ++ [Ext.z]) := by
      have e : liftCode (rowsPhi 5) (b >>> 21) = liftCode (rowsPhi 5) ((b >>> 8) >>> 7 >>> 6) := by
        rw [← Nat.shiftRight_add,← Nat.shiftRight_add]
      rw [e]; exact hw.rels.1.1.1
    obtain ⟨_,_,_,_,_,he,q0,q1,q2,q3⟩ := phi_bits r4 rfl
    simp only [List.cons.injEq,and_true] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    rw [Nat.testBit_shiftRight] at q0 q1 q2 q3
    have hm' : [v1,v2,v3,W0,W1,W2,W3,T].map (fun e => (e.x).val) = [f.x 1,f.x 2,f.x 3,f.w 0,f.w 1,f.w 2,f.w 3,s.t] := by
      rw [← hu,← hm,List.map_map]; rfl
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm'
    obtain ⟨_,_,_,m0,m1,m2,m3,mt⟩ := hm'
    have zT : Ext.z * T ≠ T := fun h => Ext.z_ne (mul_eq_right.mp h)
    have ktest (W : Ext a.ker (a.restr j) l.restr) (β : Bool) (h : W*T*W⁻¹ = if β then Ext.z*T else T) (hc : T.x*W.x = W.x*T.x) :
        j T.x.val W.x.val + j W.x.val T.x.val = if β then 1 else 0 := by
      have := cross_ext (l := l.restr) hc T W rfl rfl
      cases β
      · exact this.mpr h
      · refine (scalar_cases _).resolve_left fun h0 => zT ?_
        have h3 := this.mp h0
        rw [h] at h3; exact h3
    have phi0 (w) (hw : w ∈ series Q 1) : a.c w = 0 := Std.hom_zero s.A_mul hw
    let tk : a.ker := ⟨s.t,phi0 _ s.t1⟩
    have hT : T.x = tk := Subtype.ext mt
    have central (u : a.ker) : tk*u = u*tk := Subtype.ext (s.t_comm u.val).symm
    let χ (q : Q) : F := j s.t q + j q s.t
    have χmul : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, χ (p*q) = χ p + χ q := fun p hp q hq =>
      cross_mul l.restr central ⟨p,phi0 p hp⟩ ⟨q,phi0 q hq⟩
    have χw (W : Ext a.ker (a.restr j) l.restr) (q : Q) (hq : W.x.val = q) (β : Bool) (h : W*T*W⁻¹ = if β then Ext.z*T else T) :
        χ q = if β then 1 else 0 := by
      have := ktest W β h (by rw [hT]; exact central _)
      rw [hT,hq] at this; exact this
    have c0 := χw W0 _ m0 _ q0
    have c1 := χw W1 _ m1 _ q1
    have c2 := χw W2 _ m2 _ q2
    have c3 := χw W3 _ m3 _ q3
    rw [h1] at c1
    rw [h2] at c2
    rw [h3'] at c3
    -- Auswertung über das Gerüst
    let g (q : Q) : F := χ q + (if b.testBit 25 then 1 else 0) * s.a q
    have gmul : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q := fun p hp q hq => by
      change χ _ + _ = (χ _ + _) + (χ _ + _); rw [χmul p hp q hq,s.a_mul p hp q hq]; ring
    have gl : ∀ q ∈ f.tailList, g q = 0 := by
      intro q hq
      have : f.tailList = [f.w 0,f.w 1,f.w 2,f.w 3,s.t] := rfl
      rw [this] at hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      have wa (m) (hm : m < 4) : s.a (f.w m) = if 0 = m then 1 else 0 := by
        rw [← f.W0 _ (f.w_mem m hm),f.W_w 0 (by decide) m hm]
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · change χ _ + _ = 0; rw [c0,wa 0 (by decide)]
        rw [show 21+4 = 25 from rfl]; split <;> decide
      · change χ _ + _ = 0; rw [c1,wa 1 (by decide)]; simp
      · change χ _ + _ = 0; rw [c2,wa 2 (by decide)]; simp
      · change χ _ + _ = 0; rw [c3,wa 3 (by decide)]; simp
      · change (_ + _) + _ = (0:F); rw [dbl,s.a_t]; simp
    have χa (q : Q) (hq : q ∈ series Q 1) : χ q = (if b.testBit 25 then 1 else 0) * s.a q := by
      obtain ⟨n,_,hn⟩ := f.reach 0 4 rfl q fun i _ => Std.hom_zero (f.X_mul i) hq
      have h3 := (Frame.read_list f.tailList f.tail_mem n g gmul).2
      have hn : q = word f.tailList n := hn
      rw [← hn,Finset.sum_eq_zero fun i _ => by
        have := gl (f.tailList[i.val]) (List.getElem_mem _)
        split
        · exact this
        · rfl] at h3
      exact CharTwo.add_eq_zero.mp h3
    constructor
    · rintro ⟨t',ht,g',hg1,hr⟩
      by_contra hb
      rw [Bool.not_eq_true] at hb
      rcases s.t_all t' ht with rfl | rfl
      · have h4 : a.c (g'^2) = 0 := phi0 _ (p1 g')
        rw [l.1 _ h4,l.2.1 _ h4,add_zero] at hr; exact zero_ne_one hr
      · have h4 : χ (g'^2) = 1 := hr
        rw [χa _ (p1 g'),hb] at h4; simp at h4
    · intro hb
      refine ⟨s.t,s.t_mem,s.z,s.A_z,?_⟩
      change χ (s.z^2) = 1
      rw [χa _ (p1 _),hb,s.a_sq,s.A_z,s.C_z]; simp

section code

variable (x : Code 4 4 1)

theorem size0 : Nat.card x.Q = 2^9 := by
  have := x.shape 0; rwa [series_zero,Subgroup.card_top] at this

theorem size1 : Nat.card (series x.Q 1) = 2^5 := x.shape 1

theorem sizeQ : Nat.card (x.Q ⧸ series x.Q 1) = 2^4 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (series x.Q 1)
  rw [size0 x,size1 x,show 2^9 = 2^4*2^5 from rfl] at h
  exact (Nat.eq_of_mul_eq_mul_right (by decide) h).symm

/-- x hat eine Karte vom Typ y mit Form c. -/
def At (y : Typ) (c : Bits) : Prop := ∃ s : Std x.Q x.a.c, Nonempty (Chart s y c)

theorem at_some : ∃ y c, At x y c := by
  obtain ⟨s⟩ := x.std
  obtain ⟨y,c,h⟩ := chart s (sizeQ x) (size1 x)
  exact ⟨y,c,s,h⟩

end code

namespace Piece

variable {y : Typ} {c : Bits} (p : Piece y c)

/-- Lage eines Codes: Bahn seiner Maske. -/
def Spot (x : Code 4 4 1) (o : Orbits p.m p.gs) : Prop := ∃ (s : Std x.Q x.a.c) (k : Chart s y c) (f : Frame s 4 4 (tabS y c) (tabP y c))
  (S : Site x.a (rowR y c) (rowsU y c)) (b : ℕ), f.X = k.X ∧ f.W = k.W ∧ S.x :: S.us.map Subtype.val = f.list 0 4 ∧
    b ∈ normalBits (rowsU y c) ∧ Tag x.law.restr (rowsU y c) S.us b ∧ lab p.pv p.m p.gs b = some o

theorem lab_none {b : ℕ} : lab p.pv p.m p.gs b = none ↔ b.testBit 25 = false := by
  have hm : p.m < p.pv.length := by have := p.len; have := p.basis.len; omega
  have h : p.pv[p.m] = 25 := by have := p.top; rwa [List.getElem?_eq_getElem hm,Option.some.injEq] at this
  unfold lab labN
  rw [gather_bit _ _ _ hm,h]
  cases b.testBit 25 <;> simp

include p in
theorem low_bits {b : ℕ} (hb : b ∈ normalBits (rowsU y c)) : b.testBit 29 = false ∧ b.testBit 32 = false ∧ b.testBit 34 = false := by
  rw [← p.basis.apply_gather b hb]
  exact ⟨apply_bit_zero _ _ (fun c hc => (p.low c hc).1) _,apply_bit_zero _ _ (fun c hc => (p.low c hc).2.1) _,apply_bit_zero _ _ (fun c hc => (p.low c hc).2.2) _⟩

theorem spot_exists (x : Code 4 4 1) (h : At x y c) : ∃ o, p.Spot x o := by
  obtain ⟨s,⟨k⟩⟩ := h
  obtain ⟨f,h1,h2⟩ := k.frame
  obtain ⟨S,hS⟩ := Duo.Frame.site f (size0 x)
  obtain ⟨b,hb,ht⟩ := Tag.exist x.law.restr S.inner p.bounded.1
  have hl := p.low_bits hb
  have hr := (rise_iff k hS x.law ht hl.1 hl.2.1 hl.2.2).mp x.rise
  cases ho : lab p.pv p.m p.gs b with
  | none => rw [p.lab_none,hr] at ho; cases ho
  | some o => exact ⟨o,s,k,f,S,b,h1,h2,hS,hb,ht,ho⟩

theorem spot_same {x x' : Code 4 4 1} {o o' : Orbits p.m p.gs} (h : p.Spot x o) (h' : p.Spot x' o') : Code.Same x x' ↔ o = o' := by
  obtain ⟨s,k,f,S,b,_,_,_,h4,h5,h6⟩ := h
  obtain ⟨s',k',f',S',b',i1,i2,i3,i4,i5,i6⟩ := h'
  constructor
  · intro hr
    have := lab_related (pv := p.pv) (m := p.m) (gs := p.gs) x.law x'.law S S'
      (full i1 i2 i3 p.bounded p.basis p.ok p.words p.auto) h4 i4 h5 i5 hr
    rw [h6,i6] at this; exact Option.some.inj this
  · rintro rfl
    exact related_lab p.ok p.bounded p.basis p.words' p.len x.law x'.law S S' h4 i4 h5 i5 (h6.trans i6.symm) (by rw [h6]; simp)

theorem spot_onto (o : Orbits p.m p.gs) : ∃ x : Code 4 4 1, At x y c ∧ p.Spot x o := by
  obtain ⟨n,rfl⟩ := Quot.exists_rep o
  let k := Mod.chart p.span
  obtain ⟨f,h1,h2⟩ := k.frame
  obtain ⟨S,hS⟩ := Duo.Frame.site f Mod.card
  let N := n.val ^^^ 2^p.m
  have hn := top_bit n.isLt
  have hN : N < 2^p.bs.length := by
    rw [p.len]; exact Nat.xor_lt_two_pow (lt_trans n.isLt (Nat.pow_lt_pow_right (by decide) (by omega))) (Nat.pow_lt_pow_right (by decide) (by omega))
  let b := applyBits p.bs N
  have hb : b ∈ normalBits (rowsU y c) := p.basis.normal N
  have hlab : lab p.pv p.m p.gs b = some (Quot.mk _ n) := by
    unfold lab labN
    rw [p.basis.gather_apply N hN,ite_eq_left hn.1]
    exact congrArg some (congrArg _ (Fin.ext hn.2))
  obtain ⟨j0,l0,ht⟩ := Tag.real S.inner p.bounded.1 hb
  classical
  let a : Base (Mod y c) := Mod.base
  let j (u v : Mod y c) : F := if h : u ∈ a.ker ∧ v ∈ a.ker then j0 ⟨u,h.1⟩ ⟨v,h.2⟩ else 0
  have hj (u v : a.ker) : j u v = j0 u v := dite_eq_left ⟨u.property,v.property⟩
  have l : a.Law j := by
    refine ⟨fun x hx => (hj 1 ⟨x,hx⟩).trans (l0.1 _),fun x hx => (hj ⟨x,hx⟩ 1).trans (l0.2.1 _),fun u v w hu hv hw => ?_⟩
    have := l0.2.2 ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
    rw [← hj,← hj,← hj,← hj] at this; exact this
  have ht' : Tag l.restr (rowsU y c) S.us b := by
    have := ht.move (l' := l.restr) (MulEquiv.refl _) (fun _ => 0) fun u v => by
      change j0 u v + 0 = 0 + 0 + j u v
      rw [hj]; ring
    rwa [show S.us.map (MulEquiv.refl a.ker) = S.us from List.map_id _] at this
  have hl := p.low_bits hb
  have hr : Rise a j 2 := (rise_iff k hS l ht' hl.1 hl.2.1 hl.2.2).mpr (by
    cases hc : b.testBit 25
    · rw [p.lab_none.mpr hc] at hlab; cases hlab
    · rfl)
  exact ⟨{ Q := Mod y c, shape := Mod.shape p.span, skip := Mod.skip p.span, a := a, j := j, law := l, rise := hr },
    ⟨_,⟨k⟩⟩,_,k,f,S,b,h1,h2,hS,hb,ht',hlab⟩

end Piece

/-! ### Zusammensetzen -/

/-- Alle Schritte sind Involutionen. -/
theorem gene_inv (y : Typ) (c : Bits) {g : Word} (hg : g ∈ genes y) : Flat.Mask.act 20 g (Flat.Mask.act 20 g c) = c := by
  have x3 (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl
  have sh (i j : D) (hne : i ≠ j) : Flat.Mask.act 20 (shear2 i j) (Flat.Mask.act 20 (shear2 i j) c) = c :=
    same_vals (fun x => by rw [(shear_val _ hne x).1,(shear_val _ hne _).1]; exact congrArg _ (Flat.L.transv_twice hne x))
      fun x => by rw [(shear_val _ hne x).2,(shear_val _ hne _).2]; exact congrArg _ (Flat.L.transv_twice hne x)
  rcases genes_cases y hg with ⟨i,j,_,hne,rfl⟩ | ⟨_,rfl⟩ | rfl | rfl | rfl | rfl
  · exact sh i j hne
  · exact sh 1 0 (by decide)
  · exact same_vals (fun x => by rw [(shiftA_val y _ x).1,(shiftA_val y _ x).1,x3]) fun x => by rw [(shiftA_val y _ x).2,(shiftA_val y _ x).2]
  · exact same_vals (fun x => by rw [(shiftB_val y _ x).1,(shiftB_val y _ x).1,x3]) fun x => by rw [(shiftB_val y _ x).2,(shiftB_val y _ x).2]
  · exact same_vals (fun x => by rw [(mixA_val _ x).1,(mixA_val _ x).1,(mixA_val _ x).2,x3]) fun x => by rw [(mixA_val _ x).2,(mixA_val _ x).2]
  · exact same_vals (fun x => by rw [(mixB_val _ x).1,(mixB_val _ x).1]) fun x => by rw [(mixB_val _ x).2,(mixB_val _ x).2,(mixB_val _ x).1,x3]

/-- Karten bleiben in der Bahn erhalten. -/
theorem at_orbit {x : Code 4 4 1} {y : Typ} {c c' : Bits} (h : At x y c) (ho : orbit y c = orbit y c') : At x y c' := by
  have fwd {c : Bits} {g : Word} (hg : g ∈ genes y) (h : At x y c) : At x y (Flat.Mask.act 20 g c) := by
    obtain ⟨s,⟨k⟩⟩ := h
    exact k.move hg
  have step (c c' : Bits) (he : edge 20 (genes y) c c') : At x y c ↔ At x y c' := by
    obtain ⟨g,hg,rfl⟩ := he
    refine ⟨fwd hg,fun h => ?_⟩
    have := fwd hg h
    rwa [gene_inv y c hg] at this
  have : ∀ c c', Relation.EqvGen (edge 20 (genes y)) c c' → (At x y c ↔ At x y c') := by
    intro c c' h
    induction h with
    | rel _ _ h => exact step _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact (this c c' (Quot.eqvGen_exact ho)).mp h

/-- Endsatz: Vertreter der Formen samt geprüfter Daten. -/
theorem card_pieces {I : Type} [Finite I] (y : I → Typ) (c : I → Bits) (p : ∀ i, Piece (y i) (c i))
    (apart : ∀ i i', y i = y i' → orbit (y i) (c i) = orbit (y i) (c i') → i = i')
    (cover : ∀ x : Code 4 4 1, ∃ i, At x (y i) (c i)) :
    Nat.card (Labels 4 4 1) = Nat.card (Σ i, Orbits (p i).m (p i).gs) := by
  choose r hr hs using fun o : Σ i, Orbits (p i).m (p i).gs => (p o.1).spot_onto o.2
  have fin (i) : Finite (Orbits (p i).m (p i).gs) := Quot.finite _
  refine Code.card_of_system le_rfl r (fun o o' h => ?_) fun x => ?_
  · obtain ⟨i,o⟩ := o
    obtain ⟨i',o'⟩ := o'
    obtain ⟨s,⟨k⟩⟩ := hr ⟨i,o⟩
    obtain ⟨s',⟨k'⟩⟩ := hr ⟨i',o'⟩
    have h0 := h
    obtain ⟨P,_,hP,_⟩ := h0
    -- beide Karten auf derselben Gruppe
    have hk : ∃ t : Std (r ⟨i,o⟩).Q (r ⟨i,o⟩).a.c, Nonempty (Chart t (y i') (c i')) := ⟨s'.comap P hP,⟨k'.comap P hP⟩⟩
    obtain ⟨t,⟨kt⟩⟩ := hk
    have ey : y i = y i' := (k.typ_eq kt).1
    have ei : i = i' := apart i i' ey (by
      have : ∀ y', y i = y' → Chart t y' (c i') → orbit (y i) (c i) = orbit (y i) (c i') := by
        rintro _ rfl k2; exact k.orbit_eq k2
      exact this _ ey kt)
    subst ei
    have := ((p i).spot_same (hs ⟨i,o⟩) (hs ⟨i,o'⟩)).mp h
    exact congrArg (Sigma.mk i) this
  · obtain ⟨i,hi⟩ := cover x
    obtain ⟨o,ho⟩ := (p i).spot_exists x hi
    exact ⟨⟨i,o⟩,((p i).spot_same ho (hs ⟨i,o⟩)).mpr rfl⟩

end Gruppen2048.Chain.Two.Duo
