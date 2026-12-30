module

public import Gruppen2048.LayerRootRowNarrowMove

/-! Generator-restricted specialization of the common motion test.
Generated from the original proofs by LayerRootRowNarrow.py. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


namespace Motion
variable (b : Motion d e) (M : Mat) (D : Deck) (t u : F2) (g : Layout d)

def narrowRel (h : ℕ) : Bool := decide (
  checkEq (b.lw 0) zero = true ∧
  (∀ (i : Fin e) (j : Bits e), j.val < 2^i.val ∨ (∃ l : Fin e, j.val = 2^l.val) →
    checkEq (b.lw ((2^i.val) ^^^ j.val))
    (add D.T (add D.T (b.lw (2^i.val)) (b.lw j.val)) (b.ww M D t u h (2^i.val) j.val)) = true) ∧
  (∀ (i : Fin d) (j : Fin e),
    checkEq (add D.T (action M D i (b.lw (2^j.val))) (b.mixed M D t u h i (2^j.val)))
      (b.reversed M D t u h i (2^j.val)) = true) ∧
  (∀ i : Fin d, checkEq (b.xx M D t u g h i i) (b.lw (D.crossAt i i)) = true) ∧
  (∀ i j : Fin d, i < j →
    let v := D.crossAt i j ^^^ D.crossAt j i
    checkEq (b.xx M D t u g h i j)
      (add D.T (add D.T (b.lw v) (b.xx M D t u g h j i)) (b.wx M D t u h v j i)) = true))


variable {n : ℕ} (B : Bank n) (a : Aff) (E : Excerpt n)

def narrowMotion (h : ℕ) :=
  let v := varsAt 0 n
  let w := lit a.base ++ lmap (applyBits a.cols) v
  b.checkLift M B.D h && b.narrowRel M B.D (atExcerpt B E d e w) (atExcerpt B E d e v) g h

variable {b M B a g E}

theorem evalNarrow (hv : E.Valid B d e) (x : ℕ) (v : Program) (p q : HWord) :
    read x (atExcerpt B E d e v p q) =
      B.atWord d e (applyProg x v) (readW x p) (readW x q) := by
  rw [atExcerpt_eq hv,eval_clipped]
set_option maxHeartbeats 1500000 in
theorem narrow_ok (hg : ∀ i j, AdditiveX (g i j)) (he : E.Valid B d e) (ht : b.narrowMotion M g B a E h = true) (i : Bits n) :
    B.checksNarrow g M e h (a.src i.val) i.val (b.concrete h i.val) = true := by
  have hv : applyProg i.val (varsAt 0 n) = i.val := by
    rw [eval_varsAt,Nat.shiftRight_zero,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hz,hw,hm,hq,hs⟩ := of_decide_eq_true hr
  refine Bool.and_eq_true_iff.mpr ⟨b.lift_ok M B.D i.val hl,decide_eq_true ?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := checkEq_ok i.val hz
    rw [eval_lw (h:=h),eval_zero] at hh
    exact hh
  · intro j k hc
    have hh := checkEq_ok i.val (hw j k hc)
    simp only [ww,gap,eval_add,eval_lw (h:=h),eval_minus,eval_lift,evalNarrow he,eval_const,
      eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k
    have hh := checkEq_ok i.val (hm j k)
    simp only [mixed,reversed,gap,eval_add,eval_action,eval_lw (h:=h),eval_minus,eval_lift,
      evalNarrow he,eval_const,eval_img (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j
    have hh := checkEq_ok i.val (hq j)
    simp only [xx,eval_minus,eval_lift,eval_add,eval_inc hg,evalNarrow he,eval_const,eval_img (h:=h),
      eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh
  · intro j k hjk
    have hh := checkEq_ok i.val (hs j k hjk)
    simp only [xx,wx,gap,eval_minus,eval_lift,eval_add,eval_inc hg,evalNarrow he,eval_const,eval_mul,
      eval_img (h:=h),eval_lw (h:=h),eval_append,eval_lit,eval_bits,hv] at hh
    exact hh

#print axioms narrow_ok
end Motion
open Packed Start

variable {m n l f : ℕ} {G : Grid d k m} {g : Layout d} {B : Bank n}
    {seed : Seed r} {q0 : Fin l → ℕ} {sl : Fin l → List ℕ} {js : List ℕ}

theorem narrowExplain (hprep : Prepared G g B seed l (Table.tags q0 sl) js)
    (hg : ∀ i j, AdditiveX (g i j)) (p : Sym r) (c : Eval.Code)
    {Q : First e} {Z : First h} {U : V k ≃* V k} {M : Mat}
    (hf : Fast.Fits M p.val Q Z U) (ha : A.Admits A (p.val,Q,Z))
    (hc : ∀ x z, lin U (r.C x z) = r.C (p.val x) (Z z))
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) p.val U)
    (b : Motion d e) (a : Aff) (ws ts perm : List ℕ)
    (hr : c.r = l) (hlen : c.cols.length = f + l)
    (hord : GoodMatrix c.cols.length perm) (hs : Eval.shape c.m c.rows c.cols.length = true)
    (hd : G.Cert (LinearMap.range (deltaTop p.val U)) ws)
    (hk : cutTest m c.m (js++ws) ts = true)
    (hi : a.test n f = true)
    {E : Excerpt n} (hv : E.Valid B d e) (hb : b.narrowMotion M g B a E h = true)
    (he : codeTest c m f q0 sl a b.q ts perm = true) : seed.start.Explains p c := by
  obtain ⟨s,u,hsrc,hfix,hin,hstay,hfull⟩ := a.cert hi
  let move : Moves n := fun i => (s.symm i,b.concrete h (s.symm i).val)
  have heq (i) : s.symm (u i) = u i := s.symm_apply_eq.mpr (hstay i).symm
  refine Fast.explainNarrow hprep p c hf ha hc ht move u ws ts perm hr hlen hord hs hd hk ?_ ?_ ?_
  · apply decide_eq_true
    exact ⟨fun _ _ h => hin h,heq,fun i hi => hfull i (s.symm_apply_eq.mp hi).symm⟩
  · intro i
    have hh := Motion.narrow_ok hg hv hb (s.symm i)
    rw [← hsrc,s.apply_symm_apply] at hh
    exact hh
  · intro i j
    simp only [agrees,move,heq,hfix,Motion.concrete]
    exact code_ok he i j


open Orb
set_option maxHeartbeats 1500000 in
theorem narrowDispatch (hprep : Prepared G g B seed l (Table.tags q0 sl) js)
    (hg : ∀ i j, AdditiveX (g i j)) (p : Sym r) (c : Eval.Code)
    {q : Vec d → Vec e} (hq : ∀ x, Binary.quad A.s x = q x)
    (f : ℕ) (M : Fast.Mat) (b : Motion d e) (a : Aff) (ws ts perm : List ℕ)
    (hp : Encodes p.val M.P)
    (hm : maps ⟨A,r⟩ q M) (hr : c.r = l) (hlen : c.cols.length = f + l)
    (hord : GoodMatrix c.cols.length perm) (hs : Eval.shape c.m c.rows c.cols.length = true)
    (hl : ws.length = m) (hd : deltaCheck G M ws hl)
    (hk : cutTest m c.m (js++ws) ts = true)
    (hi : a.test n f = true)
    {E : Excerpt n} (hv : E.Valid B d e) (hb : b.narrowMotion M g B a E h = true)
    (he : codeTest c m f q0 sl a b.q ts perm = true) : seed.start.Explains p c := by
  obtain ⟨lq,lz,lu,hc,ht⟩ := hm
  have hh : ∀ v, bitMap e M.Q (Binary.quad A.s v) = Binary.quad A.s (bitMap d M.P v) := by
    intro v
    obtain ⟨i,rfl⟩ := (unpack_bijective d).surjective v
    rw [hq,hq,bitMap_eq hp,← hp.apply]
    exact funext (hc.1 i)
  obtain ⟨Q,Z,ha,hQ,hZ⟩ := admit_columns (A:=A) (B:=A) (bitMap_as_linear hp) hh hc.2
  rw [← hZ,← bitMap_as_linear hp] at ht
  have hu := (Ops.maps_iff ..).mpr ht
  let U := LinearEquiv.ofBijective _ (hu.bijective p.val.surjective Z.surjective)
  have hf : Fast.Fits M p.val Q Z (Orb.mult U) := by
    refine ⟨⟨hp.1,hp.2.2⟩,⟨lq,fun i => ?_⟩,⟨lz,fun i => ?_⟩,⟨lu,fun i => ?_⟩⟩
    · exact (LinearMap.congr_fun hQ _).trans (bitMap_unit i)
    · exact (LinearMap.congr_fun hZ _).trans (bitMap_unit i)
    · exact bitMap_unit i
  have htop : OnTop (⟨A,r⟩ : Frame d e h k) p.val (Orb.mult U) :=
    ⟨Q,Z,ha,fun z => congrArg Multiplicative.ofAdd (hu.1 z),
      fun v z => congrArg Multiplicative.ofAdd (hu.2 v z)⟩
  exact narrowExplain hprep hg p c hf ha hu.2 htop b a ws ts perm hr hlen hord hs
    (delta_cert G _ _ hp.2.2 hf.hu.eq ws hl hd) hk hi hv hb he

#print axioms narrowDispatch
end Gruppen2048.Binary.Fourth.Layer.Symbol
