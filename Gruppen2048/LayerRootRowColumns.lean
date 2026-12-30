module

public import Gruppen2048.LayerRootRowRebase

/-! Lower column membership depends only on the common top maps and family. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Probe

open Third Third.Pairing

variable {d e h k : ℕ} {A A' : Datum d e h} {r : Next A k} {r' : Next A' k}

theorem sharedColumn (hs : A.s = A'.s) (ht : r.T = r'.T) (hc : r.C = r'.C)
    {c : Column d e h k} (hp : c.val ∈ LinearMap.ker (equations r)) :
    c.val ∈ LinearMap.ker (equations r') := by
  have he : equations r = equations r' := by
    apply LinearMap.ext
    intro x
    funext a b
    change test r x a b = test r' x a b
    rw [test,test,ht,hc,hs]
  rwa [← he]

#print axioms sharedColumn
end Gruppen2048.Binary.Fourth.Layer.Probe
