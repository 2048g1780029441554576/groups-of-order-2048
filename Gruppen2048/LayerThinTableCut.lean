module

public import Gruppen2048.LayerThinTable

/-! Certify truth planes in separate slices before combining their values. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast.Bank

open Peak Symbol

variable {n d e m : ℕ} {B : Bank n} {q : PairCode} {p a b : Program}

def Plane (m : ℕ) (p a : Program) := ∀ x, x < 2 ^ m → applyProg x p = val x a

theorem planeBlock (h : blank (table m p ++ a) = true) : Plane m p a := by
  intro x hx
  have he := blank_ok x h
  rwa [val_cat,xor_zero_iff,table_ok hx] at he

theorem planeJoin (k : ℕ) (hl : Plane m (p.take k) a) (hr : Plane m (p.drop k) b) :
    Plane m p (a ++ b) := by
  intro x hx
  rw [val_cat,← hl x hx,← hr x hx,← eval_append,List.take_append_drop]

theorem planeMerge (hp : Plane m p a) (he : blank (a ++ b) = true) : Plane m p b := by
  intro x hx
  have hh := blank_ok x he
  rwa [val_cat,xor_zero_iff,← hp x hx] at hh

theorem start_planes (d e : ℕ) (hl : Plane m B.base.1 q.1) (hr : Plane m B.base.2 q.2) :
    B.start d e = B.byTable d e m q := by
  funext x y
  unfold byTable
  dsimp only
  split
  · next ht => exact Prod.ext (hl _ ht) (hr _ ht)
  · rfl

#print axioms planeBlock
#print axioms planeJoin
#print axioms planeMerge
#print axioms start_planes
end Gruppen2048.Binary.Fourth.Layer.Fast.Bank
