module

public import Gruppen2048.LayerRootRowNarrowTest
public import Gruppen2048.LayerRootRowCached

/-! Generator-restricted specialization of the common motion test.
Generated from the original proofs by LayerRootRowNarrow.py. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support ANF

variable {n : ℕ}

namespace Bank

variable (B : Bank n) (s : Seed r) (v : Vec n → Sheet r)

variable (g : Layout d) (M : Mat)

def checksNarrow (e h : ℕ) (x y : ℕ) (b : Shift) :=
  b.liftTest M B.D h && b.narrowTest M B.D (B.atWord d e x) (B.atWord d e y) g e h

variable {B s v g M} {P : First d} {Q : First e} {Z : First h} {U : V k ≃* V k}
    (hg : B.Good s v) (hf : Fits M P Q Z U) (ha : A.Admits A (P,Q,Z))
    (hc : ∀ x z, lin U (r.C x z) = r.C (P x) (Z z))
    {l : Vec n → Lower r} (hi : ∀ x, Increment r (l x).val (v x))

include hg hf ha hc hi in
theorem travelNarrow {x y : ℕ} {b : Shift} (ht : B.checksNarrow g M e h x y b = true) :
    ∃ (c : Change r) (f : Gauge r), c.P = P ∧
      c.Rel (bump r (s.t + v (unpack n x)) (upper k g b.q)) (s.t + v (unpack n y)) f := by
  simp only [checksNarrow,Bool.and_eq_true] at ht
  obtain ⟨hu,he⟩ := ht
  obtain ⟨j,hj,hw,hx⟩ := on_generators A.s P Q ha.quad_eq (fun i => unpack e b.a[i.val]!)
  obtain ⟨c,hm,hp,_⟩ := Shift.realize hg.deck hf hu hj hw hx hc
  have hleg (z) := s.legal.add (show Legal r (v z) from ⟨(hi z).norm,(hi z).law⟩)
  obtain ⟨f,_,hr⟩ := Shift.passedNarrow g hg.deck hm (hg.point x) (hg.point y) (hleg _) (hleg _) he
  exact ⟨c,f,hp,hr⟩

include hg hf ha hc hi in
theorem movingNarrow {x y : ℕ} {b : Shift} {p : Start.Sym r} (hp : P = p.val)
    (ht : B.checksNarrow g M e h x y b = true) :
    ∃ j w, p • s.start.classOf (l (unpack n x),j) = s.start.classOf (l (unpack n y),w) := by
  obtain ⟨_,_,he,hr⟩ := travelNarrow hg hf ha hc hi ht
  exact s.move (hi _) (hi _) (he.trans hp) hr

include hg hf ha hc hi in
theorem stayingNarrow {x : ℕ} {b : Shift} {p : Start.Sym r} (hp : P = p.val)
    (ht : B.checksNarrow g M e h x x b = true) :
    ∃ j, p • s.start.classOf (l (unpack n x),j) =
      s.start.classOf (l (unpack n x),j+upper k g b.q) := by
  obtain ⟨_,_,he,hr⟩ := travelNarrow hg hf ha hc hi ht
  exact s.fixed (hi _) (he.trans hp) hr

#print axioms movingNarrow
#print axioms stayingNarrow

end Bank
open Start
section
variable {n f : ℕ} {l : Vec n → Lower r} {s : Seed r} {p : Sym r} {U : V k ≃* V k}
    {B : Bank n} {v : Vec n → Sheet r} {Q : First e} {Z : First h} {M : Mat}
    {g : Layout d} {b : Moves n} {ix : Bits f → Bits n}

theorem fixed_cellsNarrow (hg : B.Good s v) (hi : ∀ x, Increment r (l x).val (v x))
    (hL : Function.Bijective (fun i => s.start.indexOf (l i)))
    (hf : Fits M p.val Q Z U) (ha : A.Admits A (p.val,Q,Z))
    (hc : ∀ x z, lin U (r.C x z) = r.C (p.val x) (Z z))
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) p.val U)
    (hix : indexTest b ix = true)
    (hb : ∀ x : Bits n, B.checksNarrow g M e h x.val (b x).1.val (b x).2 = true) :
    Function.Injective (fun i => s.start.indexOf (select l ix i)) ∧
    (∀ z : Points r, p • z = z → ∃ i, z ∈ s.start.cell (select l ix i)) ∧
    ∀ i, ∃ t, p • s.start.classOf (select l ix i,t) =
      s.start.classOf (select l ix i,t+shiftAt k g b ix i) := by
  obtain ⟨hin,hfi,hco⟩ := of_decide_eq_true hix
  refine ⟨fun i j he => (decode f).symm.injective
    (hin _ _ ((decode n).injective (hL.1 he))),?_,?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := hL.2 (s.start.projectCell z)
    obtain ⟨i,rfl⟩ := (decode n).surjective x
    obtain ⟨w,hw⟩ := (s.start.projectCell_eq z _).mp hx.symm
    obtain ⟨u,t,he⟩ := Bank.movingNarrow (p:=p) hg hf ha hc hi rfl (hb i)
    have hh := s.start.affine p ht he (w-u)
    rw [add_sub_cancel] at hh
    change s.start.classOf (l (unpack n i.val),w) = z at hw
    rw [hw,hz] at hh
    have hc' : (b i).1 = i := (decode n).injective (hL.1
      (Subtype.ext (s.start.cell_eq (hh.symm.trans hw.symm))))
    obtain ⟨j,hj⟩ := hco i hc'
    refine ⟨decode f j,w,?_⟩
    rw [select,Equiv.symm_apply_apply,hj]
    exact hw
  · intro i
    let j := (decode f).symm i
    have hh := hb (ix j)
    rw [hfi j] at hh
    exact Bank.stayingNarrow (p:=p) hg hf ha hc hi rfl hh

#print axioms fixed_cellsNarrow

end
open Third.Pairing.Fold Packed Probe Start

variable {m n l f : ℕ} {G : Grid d k m} {g : Layout d} {B : Bank n}
    {seed : Seed r} {tags : ℕ → List ℕ} {js : List ℕ}

theorem explainNarrow (hprep : Prepared G g B seed l tags js) (p : Sym r) (c : Eval.Code)
    {Q : First e} {Z : First h} {U : V k ≃* V k} {M : Mat}
    (hf : Fits M p.val Q Z U) (ha : A.Admits A (p.val,Q,Z))
    (hc : ∀ x z, lin U (r.C x z) = r.C (p.val x) (Z z))
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) p.val U)
    (b : Moves n) (ix : Bits f → Bits n) (ws ts perm : List ℕ)
    (hr : c.r = l) (hlen : c.cols.length = f + l)
    (hord : GoodMatrix c.cols.length perm) (hs : Eval.shape c.m c.rows c.cols.length = true)
    (hd : G.Cert (LinearMap.range (deltaTop p.val U)) ws)
    (hk : cutTest m c.m (js++ws) ts = true)
    (hix : indexTest b ix = true)
    (hb : ∀ x : Bits n, B.checksNarrow g M e h x.val (b x).1.val (b x).2 = true)
    (he : ∀ i j, agrees c m l tags b ix ts perm i j) : seed.start.Explains p c := by
  subst l
  obtain ⟨v,u,w,hg,hi,hL,hw,hu,hj,ho⟩ := hprep
  obtain ⟨hin,hco,hsh⟩ := fixed_cellsNarrow hg hi hL hf ha hc ht hix hb
  obtain ⟨ord,hord'⟩ := ordering perm hlen hord
  let K := kernelAt r p U
  have hcut : Cut G K c.m ts := project (hj.join hd) hk
  refine seed.start.explains_by_offset p ht c (select u ix) w (shiftAt k g b ix) ord
    hin hco hw hsh hcut.dim ?_
  intro x
  obtain ⟨⟨i,j⟩,rfl⟩ := ord.symm.surjective x
  obtain ⟨y,rfl⟩ := (decode f).surjective i
  obtain ⟨z,rfl⟩ := (decode c.r).surjective j
  rw [ord.apply_symm_apply]
  dsimp only [select,shiftAt]
  rw [Equiv.symm_apply_apply]
  intro q hq
  obtain ⟨a,ha',hflat⟩ := ho (ix y).val z.val
  have hdif : q-a ∈ K := (show J A.s 1 r.T r.C ≤ K from le_sup_left) (hq.unique ha')
  let t := upper k g (b (ix y)).2.q
  have hv : q-t ∈ K ↔ a-t ∈ K := by
    rw [show q-t = (q-a)+(a-t) by abel]
    exact K.add_mem_iff_right hdif
  change Eval.Holds c (ord.symm (unpack f y.val, unpack c.r z.val)) ↔ q-t ∈ K
  rw [hv,hord',read_code c hs]
  apply (he y z).trans
  symm
  apply hcut.member
  rw [map_sub,hflat,hu,unpack_xor,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]

#print axioms explainNarrow

end Gruppen2048.Binary.Fourth.Layer.Fast
