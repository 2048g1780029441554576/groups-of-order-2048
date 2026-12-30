module

public import Gruppen2048.LayerSymbolTests
public import Gruppen2048.LayerSymbolCode

/-! Verbindung der symbolischen Bewegungen mit den gemeinsamen Startdaten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


open Packed Start

variable {m n l f : ℕ} {G : Grid d k m} {g : Layout d} {B : Bank n}
    {seed : Seed r} {q0 : Fin l → ℕ} {sl : Fin l → List ℕ} {js : List ℕ}

theorem explain (hprep : Prepared G g B seed l (Table.tags q0 sl) js)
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
    (hb : b.check M g B a h = true)
    (he : codeTest c m f q0 sl a b.q ts perm = true) : seed.start.Explains p c := by
  obtain ⟨s,u,hsrc,hfix,hin,hstay,hfull⟩ := a.cert hi
  let move : Moves n := fun i => (s.symm i,b.concrete h (s.symm i).val)
  have heq (i) : s.symm (u i) = u i := s.symm_apply_eq.mpr (hstay i).symm
  refine Fast.explain hprep p c hf ha hc ht move u ws ts perm hr hlen hord hs hd hk ?_ ?_ ?_
  · apply decide_eq_true
    exact ⟨fun _ _ h => hin h,heq,fun i hi => hfull i (s.symm_apply_eq.mp hi).symm⟩
  · intro i
    have hh := Motion.check_ok hg hb (s.symm i)
    rw [← hsrc,s.apply_symm_apply] at hh
    exact hh
  · intro i j
    simp only [agrees,move,heq,hfix,Motion.concrete]
    exact code_ok he i j

#print axioms explain
end Gruppen2048.Binary.Fourth.Layer.Symbol
