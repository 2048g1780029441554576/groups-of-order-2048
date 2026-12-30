module

public import Gruppen2048.LayerMotionExplain

/-! Zeilenschnittstelle für 5222 mit den gemeinsam gewählten Stabilisatorvertretern. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support Fast Packed Start

variable {n l f : ℕ}

abbrev codeAt (i : I) (j : Jobs i) := ((block i).entries.get j).code

def matrices (i : I) (j : Jobs i) : Mat :=
  ⟨orbCols i j,orbQs i j,orbZs i j,orbUs i j⟩

abbrev deltaCheck (M : Mat) (ws : List ℕ) (hl : ws.length = 30) :=
  ∀ i : Fin ws.length, ∀ j : Fin 30,
    deltaEntry (fun a => unpack 5 M.P[a.val]!) (fun a => unpack 2 M.U[a.val]!)
      (F0.grid.slot (i.cast hl)) (F0.grid.slot j) = unpack 30 (ws.get i) j

theorem dispatch (i : I) (j : Jobs i) {B : Bank n} {tags : ℕ → List ℕ} {js : List ℕ}
    (hprep : Prepared F0.grid layout B (seeds i) l tags js)
    (M : Mat) (b : Moves n) (ix : Bits f → Bits n) (ws ts perm : List ℕ)
    (hM : matrices i j = M)
    (hm : M.Q.length = 2 ∧ M.Z.length = 2 ∧ M.U.length = 2)
    (hr : (codeAt i j).r = l) (hlen : (codeAt i j).cols.length = f + l)
    (hord : GoodMatrix (codeAt i j).cols.length perm)
    (hs : Eval.shape (codeAt i j).m (codeAt i j).rows (codeAt i j).cols.length = true)
    (hl : ws.length = 30) (hd : deltaCheck M ws hl)
    (hk : cutTest 30 (codeAt i j).m (js++ws) ts = true)
    (hix : indexTest b ix = true)
    (hb : ∀ x : Bits n, B.checks layout M 2 2 x.val (b x).1.val (b x).2 = true)
    (he : ∀ y z, agrees (codeAt i j) 30 l tags b ix ts perm y z) :
    (o i).Explains (orbRep i j) (codeAt i j) := by
  subst M
  obtain ⟨Q,Z,U,hq,hz,hu,ha,ht,hc⟩ := orbRep_changes i j
  have hf : Fast.Fits (matrices i j) (orbRep i j).val Q Z (Orb.mult U) := by
    refine ⟨⟨(orbRep_enc i j).1,orbRep_unit i j⟩,⟨hm.1,fun v => ?_⟩,⟨hm.2.1,fun v => ?_⟩,
      ⟨hm.2.2,fun v => ?_⟩⟩
    · exact (LinearMap.congr_fun hq _).trans (bitMap_unit v)
    · exact (LinearMap.congr_fun hz _).trans (bitMap_unit v)
    · exact (LinearMap.congr_fun hu _).trans (bitMap_unit v)
  have hu' (v) : lin (Orb.mult U) (unit v) = unpack 2 (orbUs i j)[v.val]! := hf.hu.eq v
  have htop : OnTop (a i) (orbRep i j).val (Orb.mult U) :=
    ⟨Q,Z,ha,fun z => congrArg Multiplicative.ofAdd (ht z),fun x z =>
      congrArg Multiplicative.ofAdd (hc x z)⟩
  exact Fast.explain hprep (orbRep i j) (codeAt i j) hf ha hc htop b ix ws ts perm hr hlen hord hs
    (delta_cert F0.grid _ _ (orbRep_unit i j) hu' ws hl hd) hk hix hb he

def shifts (n : ℕ) (l : List (ℕ × Shift)) (x : Bits n) : Bits n × Shift :=
  let v := l[x.val]?.getD (0,⟨[],[],[],0⟩)
  (⟨v.1 % 2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,v.2)

def labels (n f : ℕ) (l : List ℕ) (x : Bits f) : Bits n :=
  ⟨l[x.val]! % 2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

#print axioms dispatch

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
