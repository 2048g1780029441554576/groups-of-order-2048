module

public import Gruppen2048.CubicSmallTrivial

/-! Block certificates with no external hypotheses on the families. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Sample

open Pairing Wide Packed

variable {d e n t h m w : ℕ} {ps : Places}

def check (d e m : ℕ) (ps : Places) (T : Witness.Tables) (R : Sample n t) : Bool :=
  decide (R.data.Valid d e m ps) && Witness.checkRow d n e T (R.witness d T 1)

def sum (d e m w : ℕ) (ps : Places) (L : List (Shape h t)) (rs : List (Sample n t)) :=
  (rs.map fun R => R.data.value d e m w ps L).sum

theorem block (hp : GoodPlaces d n ps) (hd : d ≤ 6) (L : List (Shape h t))
    (hn : (L.map Shape.p).Nodup) (hh : h ≤ t)
    (hc : size (L.map Shape.chart) = frames t h / frames h h)
    (hm : m*h ≤ w) (hl : d*e ≤ w)
    (hb : size (L.map Shape.chart) * 2^(d*e) < base w - 1)
    (rs : List (Sample n t))
    (hr : rs.all (check d e m ps (Witness.tables d ps)) = true)
    {k : ℕ} (hk : sum d e m w ps L rs = k) :
    ∃ f : Fin rs.length → Family d e,
      (∀ i, SolveRows hp (f i) (rs.get i).data.rows) ∧
      (∀ i, Nat.card (parent (f i)) = 1) ∧
      ∑ i, parentTotal (f i) h = k := by
  have hw (i : Fin rs.length) := Bool.and_eq_true_iff.mp
    (show decide ((rs.get i).data.Valid d e m ps) && _ = true from
      List.all_eq_true.mp hr _ (List.get_mem rs i))
  have hv (i : Fin rs.length) := of_decide_eq_true (hw i).1
  let f (i : Fin rs.length) := family hp (hv i).1
  have hf (i : Fin rs.length) : SolveRows hp (f i) (rs.get i).data.rows :=
    family_rows hp (hv i).1
  refine ⟨f, hf, fun i => Nat.le_antisymm ((rs.get i).bound hp hd (hf i) (hw i).2)
    (Nat.card_pos (α := parent (f i))), ?_⟩
  rw [← hk, sum, ← Fin.sum_univ_getElem]
  refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
  rw [List.getElem_map, (rs.get i).total hp hd (hf i) (hw i).2]
  exact ((rs.get i).data.value_eq hp (hv i) (hf i) L hn hh hc hm hl hb).symm

#print axioms block

end Gruppen2048.Binary.Third.Small.Sample
