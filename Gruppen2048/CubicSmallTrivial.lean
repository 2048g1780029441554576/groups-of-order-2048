module

public import Gruppen2048.CubicSmallBasis
public import Gruppen2048.CubicWitnessMain

/-! A parent with a trivial stabilizer contributes its entire identity score. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Packed

variable {d e n t h : ℕ} {ps : Places} {s : Family d e}

structure Sample (n t : ℕ) where
  data : Data n t
  deep : Bool
  steps : List (ℕ × List ℕ)

namespace Sample

variable (R : Sample n t)

def witness (d : ℕ) (T : Witness.Tables) (k : ℕ) : Witness.Row :=
  let c := Witness.code d T.a T.b T.c R.data.rows
  ⟨R.data.rows, c, R.data.rows.map (fun x => applyBits T.v x), R.deep, R.steps, k, t,
    ((List.range (2^d)).map fun x => Witness.shadeOf c x ^ 3).sum⟩

theorem bound (hp : GoodPlaces d n ps) (hd : d ≤ 6) (hr : SolveRows hp s R.data.rows)
    {k : ℕ} (hc : Witness.checkRow d n e (Witness.tables d ps)
      (R.witness d (Witness.tables d ps) k) = true) :
    Nat.card (parent s) ≤ k := by
  obtain ⟨s',hs',hb,_⟩ := Witness.checkRow_sound hp hd hc
  change SolveRows hp s' R.data.rows at hs'
  change Nat.card {P : First d // movedSpace P (middleSpace s) = middleSpace s} ≤ k
  rw [rows_middle hp hr, ← rows_middle hp hs']
  exact hb

theorem total (hp : GoodPlaces d n ps) (hd : d ≤ 6) (hr : SolveRows hp s R.data.rows)
    (hc : Witness.checkRow d n e (Witness.tables d ps)
      (R.witness d (Witness.tables d ps) 1) = true) (h : ℕ) :
    parentTotal s h = parentScore h (1 : parent s) := by
  have he : Nat.card (parent s) = 1 :=
    Nat.le_antisymm (R.bound hp hd hr hc) (Nat.card_pos (α := parent s))
  have : Subsingleton (parent s) := (Nat.card_eq_one_iff_unique.mp he).1
  let := Fintype.ofFinite (parent s)
  rw [parentTotal, parentMass_scores, show Nat.card (ParentMaps s s) = 1 from he,
    Nat.div_one, Finset.sum_eq_single (1 : parent s)]
  · exact fun a _ ha => (ha (Subsingleton.elim a 1)).elim
  · simp

#print axioms total

end Sample

end Gruppen2048.Binary.Third.Small
