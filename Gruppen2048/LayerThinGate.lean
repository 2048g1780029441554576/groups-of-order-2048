module

public import Gruppen2048.LayerThinMotion
public import Gruppen2048.LayerSymbolGate
public import Gruppen2048.LayerSymbolCode

/-! Dispatch the ordered certificate using the common frame data. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


open Packed Start

variable {m n l f : ℕ} {G : Grid d k m} {g : Layout d} {B : Bank n}
    {seed : Seed r} {q0 : Fin l → ℕ} {sl : Fin l → List ℕ} {js : List ℕ}

theorem thinExplain (hprep : Prepared G g B seed l (Table.tags q0 sl) js)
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
    {E : Excerpt n} (hv : E.Valid B d e) (hb : b.thin M g B a E h = true)
    (he : codeTest c m f q0 sl a b.q ts perm = true) : seed.start.Explains p c := by
  obtain ⟨s,u,hsrc,hfix,hin,hstay,hfull⟩ := a.cert hi
  let move : Moves n := fun i => (s.symm i,b.concrete h (s.symm i).val)
  have heq (i) : s.symm (u i) = u i := s.symm_apply_eq.mpr (hstay i).symm
  refine Fast.thinExplain hprep p c hf ha hc ht move u ws ts perm hr hlen hord hs hd hk ?_ ?_ ?_
  · apply decide_eq_true
    exact ⟨fun _ _ h => hin h,heq,fun i hi => hfull i (s.symm_apply_eq.mp hi).symm⟩
  · intro i
    have hh := Motion.thin_ok hg hv hb (s.symm i)
    rw [← hsrc,s.apply_symm_apply] at hh
    exact hh
  · intro i j
    simp only [agrees,move,heq,hfix,Motion.concrete]
    exact code_ok he i j


open Orb
set_option maxHeartbeats 1500000 in
theorem thinDispatch (hprep : Prepared G g B seed l (Table.tags q0 sl) js)
    (hg : ∀ i j, AdditiveX (g i j)) (p : Sym r) (c : Eval.Code)
    {q : Vec d → Vec e} (hq : ∀ x, Binary.quad A.s x = q x)
    (f : ℕ) (M : Fast.Mat) (b : Motion d e) (a : Aff) (ws ts perm : List ℕ)
    (hp : Encodes p.val M.P)
    (hm : maps ⟨A,r⟩ q M) (hr : c.r = l) (hlen : c.cols.length = f + l)
    (hord : GoodMatrix c.cols.length perm) (hs : Eval.shape c.m c.rows c.cols.length = true)
    (hl : ws.length = m) (hd : deltaCheck G M ws hl)
    (hk : cutTest m c.m (js++ws) ts = true)
    (hi : a.test n f = true)
    {E : Excerpt n} (hv : E.Valid B d e) (hb : b.thin M g B a E h = true)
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
  exact thinExplain hprep hg p c hf ha hu.2 htop b a ws ts perm hr hlen hord hs
    (delta_cert G _ _ hp.2.2 hf.hu.eq ws hl hd) hk hi hv hb he

#print axioms thinDispatch
end Gruppen2048.Binary.Fourth.Layer.Symbol
