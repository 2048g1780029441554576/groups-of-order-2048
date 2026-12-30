module

public import Gruppen2048.LayerSymbolExplain
public import Gruppen2048.LayerOrbSheet

/-! Eine gemeinsame Zeilenschnittstelle für beliebige Schichtdimensionen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Fast Third.Support Third.Pairing.Fold


open Packed Start Orb

variable {m n l : ℕ} {G : Grid d k m} {g : Layout d} {B : Bank n}
    {seed : Seed r} {q0 : Fin l → ℕ} {sl : Fin l → List ℕ} {js : List ℕ}

abbrev maps (b : Frame d e h k) (q : Vec d → Vec e) (M : Fast.Mat) :=
  M.Q.length = e ∧ M.Z.length = h ∧ M.U.length = k ∧
  Orb.Column b.1 q M.P M.Q M.Z ∧
  (high b).Check (high b) (bitMap d M.P) (bitMap h M.Z) (bitMap k M.U)

abbrev deltaCheck (G : Grid d k m) (M : Fast.Mat) (ws : List ℕ) (hl : ws.length = m) :=
  ∀ i : Fin ws.length, ∀ j : Fin m,
    deltaEntry (fun a => unpack d M.P[a.val]!) (fun a => unpack k M.U[a.val]!)
      (G.slot (i.cast hl)) (G.slot j) = unpack m (ws.get i) j

theorem xor_exchange (a b c d : ℕ) :
    a ^^^ b ^^^ (c ^^^ d) = a ^^^ c ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc,Nat.xor_assoc,← Nat.xor_assoc b c,Nat.xor_comm b c,Nat.xor_assoc]

set_option maxHeartbeats 1500000 in
theorem dispatch (hprep : Prepared G g B seed l (Table.tags q0 sl) js)
    (hg : ∀ i j, AdditiveX (g i j)) (p : Sym r) (c : Eval.Code)
    {q : Vec d → Vec e} (hq : ∀ x, Binary.quad A.s x = q x)
    (f : ℕ) (M : Fast.Mat) (b : Motion d e) (a : Aff) (ws ts perm : List ℕ)
    (hp : Encodes p.val M.P)
    (hm : maps ⟨A,r⟩ q M) (hr : c.r = l) (hlen : c.cols.length = f + l)
    (hord : GoodMatrix c.cols.length perm) (hs : Eval.shape c.m c.rows c.cols.length = true)
    (hl : ws.length = m) (hd : deltaCheck G M ws hl)
    (hk : cutTest m c.m (js++ws) ts = true)
    (hi : a.test n f = true)
    (hb : b.check M g B a h = true)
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
  exact explain hprep hg p c hf ha hu.2 htop b a ws ts perm hr hlen hord hs
    (delta_cert G _ _ hp.2.2 hf.hu.eq ws hl hd) hk hi hb he

#print axioms dispatch
end Gruppen2048.Binary.Fourth.Layer.Symbol
