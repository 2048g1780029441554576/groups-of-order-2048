module

public import Gruppen2048.CubicSupportEval
public import Gruppen2048.CubicMomentList

/-! Zeugnis eines Elternteils: aus den Kernelprüfungen folgt die Zahl
seiner Nachkommen mit zweidimensionaler letzter Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide Wide.Three Moment

/-- Die Daten eines Elternteils in angepasster Basis. -/
structure Kern where
  rs : List ℕ
  D : Codes
  w : ℕ
  ms : Mots
  kc : List (List ℕ × List ℕ)
  kb : List (List ℕ × List ℕ)
  gs : List (List ℕ × List ℕ × List ℕ)
  q : ℕ
  stab : ℕ

/-- Die Daten einer Klasse der oberen Gruppe. -/
structure Rep where
  as : List ℕ
  sp : List (List (List ℕ))
  qc : List ℕ
  yc : List ℕ
  ls : List ℕ
  fs : List ℕ
  ys : List ℕ
  wss : List (List ℕ)

def Rep.cls (R : Rep) : Cls := ⟨R.as,R.sp⟩

section Defs

variable (r n e k : ℕ) (ps : Places) (T : ℕ)

def fast (pc : List ℕ) : List ℕ :=
  (fun gs => ps.map fun p => look T gs[p.1]! gs[p.2]!) (transpose (r+n) pc)

def move (K : Kern) (M : Move) : Bool :=
  moveOk K.D (r+n) e k K.rs (tabAt e k K.w) (fast r n ps T M.pc) M

def kernMoves (K : Kern) (cs : List (List ℕ)) : Bool :=
  decide (K.kc.length = cs.length) && decide (K.kb.length = r*n) &&
  (cs.zip K.kc).all (fun p => move r n e k ps T K
    ⟨Three.columns r n (units r) p.1 0,units e,units k,p.2.1,p.2.2⟩) &&
  (List.range (r*n)).all (fun i => move r n e k ps T K
    ⟨Three.columns r n (units r) (units n) (2^i),units e,units k,K.kb[i]!.1,K.kb[i]!.2⟩)

def gensOk (K : Kern) : Bool :=
  K.gs.all fun g => matOk r g.1 && matOk e g.2.2 && decide (g.2.1.length = r) &&
    g.2.1.all (fun x => Nat.blt x (2^r)) && decide (comp g.1 g.2.1 = units r) &&
    quadOk e (fast r n ps T (Three.columns r n g.1 (units n) 0)) K.rs K.rs g.2.2

def gensOf (K : Kern) : Gens := K.gs.map fun g => (g.1,g.2.1)

def groupOk (K : Kern) (Cs : List Cls) : Bool :=
  distinct K.q 0 ((Cs.flatMap (Cls.all r (gensOf K))).map key) &&
  Nat.beq ((Cs.flatMap (Cls.all r (gensOf K))).length * (framesCalc n n * 2^(r*n))) K.stab

def repOk (K : Kern) (cs : List (List ℕ)) (R : Rep) : Bool :=
  matOk r R.as && matOk e R.qc && matOk k R.yc && dualOk k R.yc R.ys &&
  move r n e k ps T K ⟨Three.columns r n R.as (units n) 0,R.qc,R.yc,R.ls,R.fs⟩ &&
  Nat.beq R.wss.length cs.length &&
  (cs.zip R.wss).all fun p =>
    Nat.beq (boundedRank (r*n) (p.2 ++ shiftWords r n R.as p.1)) (r*n)

def cell (o : ℕ) (xs : List (ℕ × ℕ × ℕ)) (as cs ws : List ℕ) : ℕ :=
  ((List.range (2^ws.length)).map fun z => quickSum o
    (coeffPack T ps (transpose (r+n) (Three.columns r n as cs (applyBits ws z)))) xs).sum

def repVal (o : ℕ) (K : Kern) (cs : List (List ℕ)) (us : List ℕ) (R : Rep) : ℕ :=
  (fun xs => (((cs.zip us).zip R.wss).map fun p =>
    p.1.2 * (2^(r*n) * cell r n ps T o xs R.as p.1.1 p.2 / 2^p.2.length)).sum) (terms R.ys K.ms)

/-- Beitrag eines Listenabschnitts. -/
def repSum (o : ℕ) (K : Kern) (cs : List (List ℕ)) (us : List ℕ) (Rs : List Rep) : ℕ :=
  (Rs.map fun R => (Cls.all r (gensOf K) R.cls).length * repVal r n ps T o K cs us R).sum

def Piece (K : Kern) (cs : List (List ℕ)) (us : List ℕ) (Rs : List Rep) (v : ℕ) : Prop :=
  Rs.all (repOk r n e k ps T K cs) = true ∧ repSum r n ps T (ones 42 66) K cs us Rs = v

end Defs

variable {r n e k : ℕ} {ps : Places} {T : ℕ} {K : Kern} {cs : List (List ℕ)} {us : List ℕ}

theorem Piece.append {Rs Rs' : List Rep} {v v' : ℕ} (h : Piece r n e k ps T K cs us Rs v)
    (h' : Piece r n e k ps T K cs us Rs' v') :
    Piece r n e k ps T K cs us (Rs ++ Rs') (v+v') := by
  refine ⟨by rw [List.all_append,h.1,h'.1]; rfl,?_⟩
  rw [← h.2,← h'.2,repSum,repSum,repSum,List.map_append,List.sum_append]

theorem lowerOf_zero : lowerOf r n 0 = 0 := by rw [lowerOf,unpack_zero,map_zero]

theorem places_small {d m : ℕ} (hp : GoodPlaces d m ps) : ∀ p ∈ ps, p.1 < d ∧ p.2 < d := by
  intro p hpm
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hpm
  have := places_get hp ⟨i,lt_of_lt_of_eq hi hp.1⟩
  rw [getElem!_pos ps i hi] at this
  rw [this]
  exact ⟨Fin.isLt _,Fin.isLt _⟩

theorem transpose_small {d : ℕ} {pc : List ℕ} (hl : pc.length = d) :
    ∀ x ∈ transpose d pc, x < 2^d := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  unfold row
  exact lt_of_lt_of_eq (pack_bound _ pc) (congrArg (fun k : ℕ => 2^k) hl)

section Main

variable (h6 : r+n = 6) (hp : GoodPlaces (r+n) 21 ps)
    (hT : (List.range 64).all (lookOk T ps) = true)

include h6 hp hT

theorem fast_eq {pc : List ℕ} (hl : pc.length = r+n) :
    fast r n ps T pc = coeffWords ps (transpose (r+n) pc) := by
  have hg := transpose_small hl
  have hb (i : ℕ) (hi : i < r+n) : (transpose (r+n) pc)[i]! < 64 := by
    have hh : i < (transpose (r+n) pc).length := by simpa [transpose] using hi
    rw [getElem!_pos _ i hh]
    exact (hg _ (List.getElem_mem hh)).trans_eq (congrArg (fun k : ℕ => 2^k) h6)
  refine List.map_congr_left fun p hpm => ?_
  obtain ⟨h1,h2⟩ := places_small hp p hpm
  exact Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hT _ (List.mem_range.mpr (hb _ h2)))
    _ (List.mem_range.mpr (hb _ h1)))

theorem pack_eq {pc : List ℕ} (hl : pc.length = r+n) :
    coeffPack T ps (transpose (r+n) pc) = packList 42 (coeffWords ps (transpose (r+n) pc)) := by
  refine coeffPack_eq hT (by simp [transpose,h6]) (fun x hx => ?_) (fun p hpm => ?_)
  · exact (transpose_small hl x hx).trans_eq (congrArg (fun k : ℕ => 2^k) h6)
  · have := places_small hp p hpm
    rwa [h6] at this

variable {s : Family (r+n) e} (hr : SolveRows hp s K.rs)
  (M : Setup s k K.D (tabAt e k K.w))

include hr

theorem move_good {N : Move} {P : First (r+n)} {Q : First e} {Y : First k}
    (hP : Encodes P N.pc) (hQ : Encodes Q N.qc) (hY : Encodes Y N.yc)
    (h : move r n e k ps T K N = true) : M.Good P Y := by
  rw [move,fast_eq h6 hp hT hP.1] at h
  obtain ⟨h1,h2⟩ := moveOk_sound hp hr M.u M.over M.mat _ M.tab_eq N hP hQ hY h
  exact ⟨h1,Q,h2⟩

variable (hk : kernMoves r n e k ps T K cs = true) (hcs : ∀ c ∈ cs, GoodMatrix n c)

include hk

theorem shear_good (b : Lower r n) : M.Good (block (coords r n) 1 1 b) 1 := by
  simp only [kernMoves,Bool.and_eq_true] at hk
  have h4 := hk.2
  have hadd (b b' : Lower r n) : block (coords r n) 1 1 (b+b') =
      block (coords r n) 1 1 b * block (coords r n) 1 1 b' := by
    refine LinearEquiv.ext fun x => (coords r n).injective ?_
    change _ = coords r n (block (coords r n) 1 1 b (block (coords r n) 1 1 b' x))
    rw [block_apply,block_apply,block_apply]
    have h1 (w : Vec n) : (1 : First n) w = w := rfl
    have h0 (w : Vec r) : (1 : First r) w = w := rfl
    refine Prod.ext rfl ?_
    simp only [h1,h0,LinearMap.add_apply,add_assoc]
  have hz : M.Good (block (coords r n) 1 1 (0 : Lower r n)) 1 := by
    have : block (coords r n) 1 1 (0 : Lower r n) = 1 := (topHom r n).map_one
    rw [this]; exact Setup.Good.one
  have hu (i : Fin (r*n)) : M.Good (block (coords r n) 1 1 ((lowerCodec r n).symm (unit i))) 1 := by
    have h5 := List.all_eq_true.mp h4 i.val (List.mem_range.mpr i.isLt)
    have he : lowerOf r n (2^i.val) = (lowerCodec r n).symm (unit i) := by
      rw [lowerOf,deltaWords_unpack_pow]
    rw [← he]
    exact move_good h6 hp hT hr M (columns_ok (units_ok r) (units_ok n) _) (units_ok e) (units_ok k) h5
  have hb : b = ∑ i, lowerCodec r n b i • (lowerCodec r n).symm (unit i) := by
    apply (lowerCodec r n).injective
    simp only [map_sum,map_smul,LinearEquiv.apply_symm_apply]
    exact (vec_units _).symm
  rw [hb]
  refine Finset.sum_induction _ (fun b => M.Good (block (coords r n) 1 1 b) 1) (fun a b ha hb => ?_)
    hz (fun i _ => ?_)
  · rw [hadd]
    have := ha.mul hb
    rwa [one_mul] at this
  · rcases scalar_cases (lowerCodec r n b i) with h | h
    · rw [h,zero_smul]; exact hz
    · rw [h,one_smul]; exact hu i

include hcs in
theorem lower_good {c : List ℕ} (hc : c ∈ cs) :
    M.Good (block (coords r n) 1 (decode n c) 0) 1 := by
  simp only [kernMoves,Bool.and_eq_true] at hk
  obtain ⟨⟨⟨h1,_⟩,h3⟩,_⟩ := hk
  have hl : K.kc.length = cs.length := of_decide_eq_true h1
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  have hm : (cs[i],K.kc[i]'(hl.symm ▸ hi)) ∈ cs.zip K.kc := by
    rw [List.mem_iff_getElem]
    exact ⟨i,by simpa [hl] using hi,by simp⟩
  have h5 := List.all_eq_true.mp h3 _ hm
  have := columns_ok (units_ok r) (decode_encodes (hcs _ hc)) 0
  rw [lowerOf_zero] at this
  exact move_good h6 hp hT hr M this (units_ok e) (units_ok k) h5

include hcs in
theorem block_good {a : First r} {Y : First k} (ha : M.Good (block (coords r n) a 1 0) Y)
    {c : List ℕ} (hc : c ∈ cs) (b : Lower r n) :
    M.Good (block (coords r n) a (decode n c) b) Y := by
  have h1 := (ha.mul (lower_good h6 hp hT hr M hk hcs hc)).mul
    (shear_good h6 hp hT hr M hk ((decode n c).symm.toLinearMap.comp b))
  rw [mul_one,mul_one] at h1
  refine cast (congrArg (fun P => M.Good P Y) ?_) h1
  refine LinearEquiv.ext fun x => (coords r n).injective ?_
  change coords r n (block (coords r n) a 1 0 (block (coords r n) 1 (decode n c) 0
    (block (coords r n) 1 1 _ x))) = _
  simp only [block_apply]
  have e1 (w : Vec n) : (1 : First n) w = w := rfl
  have e2 (w : Vec r) : (1 : First r) w = w := rfl
  have e3 (w : Vec r) : (0 : Lower r n) w = 0 := rfl
  simp only [e1,e2,e3,zero_add,map_add]
  refine Prod.ext rfl ?_
  change decode n c ((decode n c).symm (b _)) + _ = _
  rw [LinearEquiv.apply_symm_apply]

variable (hm : motsOk (r+n) e k ps K.rs K.D.ss K.D.bs K.ms = true)

include hcs hm M in
theorem rep_value (hul : us.length = cs.length)
    (D : BlockData s (coords r n) (Subtype.val : TopGroup s → First r)) {R : Rep}
    (h : repOk r n e k ps T K cs R = true) :
    (∃ a : TopGroup s, Encodes a.val R.as) ∧
    part D 2 (representatives n cs us) (pick r R.as) =
      repVal r n ps T (ones 42 66) K cs us R := by
  simp only [repOk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨g1,g2⟩,g3⟩,g4⟩,g5⟩,g6⟩,g7⟩ := h
  have ha := mat_ok g1
  have hY := mat_ok g3
  have hcol := columns_ok ha (units_ok n) 0
  rw [lowerOf_zero] at hcol
  have hgood : M.Good (block (coords r n) (decode r R.as) 1 0) (decode k R.yc) :=
    move_good h6 hp hT hr M hcol (mat_ok g2) hY g5
  let a : TopGroup s := ⟨decode r R.as,hgood.parent⟩
  refine ⟨⟨a,ha⟩,?_⟩
  rw [pick_eq ha]
  refine (part_eq D 2 _ a).trans ?_
  rw [representatives,List.map_map,repVal]
  have hwl := Nat.beq_eq.mp g6
  have hz : (cs.zip us) = ((cs.zip us).zip R.wss).map Prod.fst := by
    rw [List.map_fst_zip (by simp [hul,hwl])]
  conv_lhs => rw [hz]
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  rintro ⟨⟨c,v⟩,ws⟩ hmem
  have hcm : c ∈ cs := (List.of_mem_zip (List.of_mem_zip hmem).1).1
  have hcw : (c,ws) ∈ cs.zip R.wss := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.getElem_zip,Prod.mk.injEq] at he
    simp only [List.length_zip] at hi
    exact List.mem_iff_getElem.mpr ⟨i,by simp only [List.length_zip]; omega,by
      simp only [List.getElem_zip,Prod.mk.injEq]; exact ⟨he.1.1,he.2⟩⟩
  have hrk := Nat.beq_eq.mp (List.all_eq_true.mp g7 _ hcw)
  have hc := decode_encodes (hcs c hcm)
  change v * D.lowerSum 2 a (decode n c) = v * _
  rw [D.lowerSum_words 2 a (decode n c) ha hc ws hrk]
  congr 3
  unfold cell
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  have hbg := block_good h6 hp hT hr M hk hcs hgood hcm (lowerOf r n (applyBits ws z))
  have hco := columns_ok ha hc (applyBits ws z)
  exact parent_quick M hp hr hm hbg hco hY g4 (pack_eq h6 hp hT hco.1)

omit hk in
theorem gens_good (hg : gensOk r n e ps T K = true) : GensOk s (gensOf K) := by
  intro g hgm
  obtain ⟨⟨g,gi,qc⟩,hx,rfl⟩ := List.mem_map.mp hgm
  have h := List.all_eq_true.mp hg _ hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h7⟩ := h
  have ha := mat_ok h1
  have hcol := columns_ok ha (units_ok n) 0
  rw [lowerOf_zero] at hcol
  rw [fast_eq h6 hp hT hcol.1] at h7
  have hpar : decode r g ∈ TopGroup s :=
    (parent_iff s _).mpr ⟨_,quad_ok hp hr hr hcol (mat_ok h2) h7⟩
  refine ⟨⟨_,hpar⟩,ha,of_decide_eq_true h3,
    fun x hxm => Nat.blt_eq.mp (List.all_eq_true.mp h4 x hxm),fun i => ?_⟩
  apply (decode r g).injective
  change decode r g ((decode r g).symm (unit i)) = _
  rw [LinearEquiv.apply_symm_apply,← ha.apply]
  have he : comp g gi = units r := of_decide_eq_true h5
  have hi : i.val < gi.length := lt_of_lt_of_eq i.isLt (of_decide_eq_true h3).symm
  have := congrArg (fun l : List ℕ => unpack r l[i.val]!) he
  simp only [comp] at this
  rw [map_bang _ hi] at this
  exact ((units_ok r).2.2 i).trans this.symm

end Main

def kernOk (r n e k : ℕ) (ps : Places) (T : ℕ) (tb : List (List ℕ)) (K : Kern)
    (cs : List (List ℕ)) (Cs : List Cls) : Bool :=
  upperOk r 21 ps K.rs && baseOk (r+n) e k 21 ps tb K.rs K.D K.w &&
  motsOk (r+n) e k ps K.rs K.D.ss K.D.bs K.ms && kernMoves r n e k ps T K cs &&
  gensOk r n e ps T K && groupOk r n K Cs

/-- Hauptsatz für ein Elternteil. -/
theorem kern_total (h6 : r+n = 6) (hp : GoodPlaces (r+n) 21 ps)
    (hT : (List.range 64).all (lookOk T ps) = true) {s : Family (r+n) e}
    (hr : SolveRows hp s K.rs) (hcs : ∀ c ∈ cs, GoodMatrix n c) (hul : us.length = cs.length)
    (hcl : ClassList (representatives n cs us)) (hst : Nat.card (parent s) = K.stab)
    {Rs : List Rep}
    (h : kernOk r n e k ps T (solveTable (r+n) ps) K cs (Rs.map Rep.cls) = true) {v : ℕ}
    (hv : Piece r n e k ps T K cs us Rs v) :
    parentTotal s 2 = v / K.stab := by
  simp only [kernOk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h7⟩ := h
  obtain ⟨M⟩ := setup hp hr K.D K.w h2
  obtain ⟨g1,g2⟩ := Bool.and_eq_true_iff.mp h7
  have hall := List.all_eq_true.mp hv.1
  have hu := upper_ok hp hr h1
  have hreps : ∀ c ∈ Rs.map Rep.cls, ∃ a : TopGroup s, Encodes a.val c.as := by
    intro c hc
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hc
    have h := hall R hR
    simp only [repOk,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨g1,g2⟩,g3⟩,g4⟩,g5⟩,g6⟩,g7⟩ := h
    have hcol := columns_ok (mat_ok g1) (units_ok n) 0
    rw [lowerOf_zero] at hcol
    exact ⟨⟨_,(move_good h6 hp hT hr M hcol (mat_ok g2) (mat_ok g3) g5).parent⟩,mat_ok g1⟩
  have hcard := hst.trans (Nat.beq_eq.mp g2).symm
  rw [framesCalc_eq] at hcard
  obtain ⟨D,hD⟩ := group_sum hu (gens_good h6 hp hT hr h5) _ K.q hreps g1 hcard
  change parentMass s 2 / Nat.card (parent s) = _
  rw [hst,hD 2 hcl,List.map_map,← hv.2,repSum]
  refine congrArg (· / K.stab) (congrArg List.sum (List.map_congr_left fun R hR => ?_))
  exact congrArg _ (rep_value h6 hp hT hr M h4 hcs h3 hul D (hall R hR)).2

#print axioms kern_total

end Gruppen2048.Binary.Third.Support
