module

public import Gruppen2048.LayerPeakOps
public import Gruppen2048.LayerThinShift

/-! Reuse truth planes for all the shifts at the origin. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast.Bank

open Peak

variable {n d e m : ℕ} {B : Bank n} {q : PairCode}

def byTable (B : Bank n) (d e m : ℕ) (q : PairCode) : Function2 := fun x y =>
  let t := arg d e x y
  if t < 2 ^ m then atX t q else B.start d e x y

theorem start_table (d e : ℕ) (hq : eqP (tbl m B.base) q = true) :
    B.start d e = B.byTable d e m q := by
  funext x y
  unfold byTable
  dsimp only
  split
  · next ht =>
    rw [← eqP_ok _ hq,at_tbl _ ht]
    rfl
  · rfl

#print axioms start_table
end Gruppen2048.Binary.Fourth.Layer.Fast.Bank
