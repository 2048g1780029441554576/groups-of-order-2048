module

public import Gruppen2048.CubicWideMinimalCode

/-! Every accepted code pair gives a distinct minimal plane. The global
mass check will imply that no admissible plane has been omitted. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing Support

variable {d r k m h : ℕ} {s : Family d r}

theorem minimal_pair (U : Planes s h) (p : SolvePairs s h) (hp : solveRange p = U.val) :
    Minimal (datum U) ↔ Minimal (ofPair p) := by
  obtain ⟨Z,hS,hB⟩ := (solveRange_eq_iff (pair U) p).mp ((pair_range U).trans hp.symm)
  have hc : (datum U).Admits (ofPair p) (1,1,Z) := ⟨fun _ => rfl,hS,hB⟩
  have he : ((1 : First d),Z) • forget (datum U) = forget (ofPair p) :=
    (move_iff _ _ _).mpr ⟨1,hc⟩
  unfold Minimal
  rw [← he,minimal_move]

namespace Minimal

def accepted (r k : ℕ) (D : Codes) := (planeList k).filter (test r (dualTables k D))

theorem accepted_le {D : Codes} (T : Universal s k)
    (hS : Table1 T.S D.ss) (hB : Table2 T.B D.bs) :
    (accepted r k D).length ≤ Nat.card (MinimalPlanes s 2) := by
  let L := accepted r k D
  have hm (i : Fin L.length) := List.mem_filter.mp (show L.get i ∈ accepted r k D from L.get_mem i)
  let f : Fin L.length → MinimalPlanes s 2 := fun i =>
    ⟨⟨planeOf T.codes (L.get i),planeOf_rank _ (hm i).1⟩,
      (minimal_pair _ (T.pairAt (hm i).1) (T.pairAt_range _)).mpr
        (test_sound T hS hB (hm i).1 (hm i).2)⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh := planeOf_inj T.codes (hm i).1 (hm j).1
      (congrArg (fun U : MinimalPlanes s 2 => U.val.val) he)
    have hn : L.Nodup := (planeList_nodup _).filter _
    exact Fin.ext ((hn.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp hh)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

def tableOk (d r k m : ℕ) (ps : Places) (tb : List (List ℕ)) (rs : List ℕ)
    (D : Codes) (n : ℕ) : Bool :=
  shapeOk d d D.cs && crossOk d m ps rs D.cs && Nat.beq D.ss.length r && shapeOk d r D.bs &&
  compatOk d r D && Nat.beq (boundedRank k (D.ss ++ D.bs.flatten)) k &&
  Nat.beq (solveDim d tb rs) k && Nat.beq (accepted r k D).length n

theorem table_sound {ps : Places} (hp : GoodPlaces d m ps) {rs : List ℕ}
    (hr : SolveRows hp s rs) {D : Codes} {n : ℕ}
    (ht : tableOk d r k m ps (solveTable d ps) rs D n = true) :
    n ≤ Nat.card (MinimalPlanes s 2) := by
  simp only [tableOk,Bool.and_eq_true,Nat.beq_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := ht
  have c1 := cross_ok hp hr h1 h2
  have c2 : Table1 (line1 r k D.ss) D.ss := line1_ok h3
  have c3 : Table2 (line2 d r k D.bs) D.bs := line2_ok (shape_ok h4).1 (shape_ok h4).2
  have hc := compat_ok c1 c2 c3 h5
  let T : Universal s k := ⟨_,_,hc,full_ok c2 c3 h6,(solve_finrank_dim hp hr).trans h7⟩
  rw [← h8]
  exact accepted_le T c2 c3

#print axioms table_sound

end Minimal

end Gruppen2048.Binary.Third.Wide
