module

public import Gruppen2048.LayerOrbLocal

/-! Eine bearbeitete Teilliste kann weiterverwendet werden, ohne dass
ihr Ledger in der nächsten Aussage vorkommt. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Support

variable {d e h k m n s t : ℕ} {a : Fin n → Frame d e h k} {a' : Fin m → Frame d e h k}

def Solved (a : Fin n → Frame d e h k) (s : ℕ) := ∃ x : Ledger a s, x.Complete

theorem Ledger.Complete.solved {x : Ledger a s} (hx : x.Complete) : Solved a s := ⟨x,hx⟩

theorem Solved.join (hx : Solved a s) (hy : Solved a' t) : Solved (Fin.append a a') (s+t) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact (hx.join hy).solved

theorem Solved.empty (a : Fin 0 → Frame d e h k) : Solved a 0 :=
  (Ledger.complete_empty a).solved

theorem Solved.finish (hx : Solved a s) (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e)
    (hh : 0 < h) (hk : 0 < k) (hj : Separate a)
    (ha : ∀ p : Fourth.Label d e h k, ∃ i P, Link (base p) (a i) P) :
    profileCount [d,e,h,k] = s := by
  obtain ⟨x,hx⟩ := hx
  exact x.remaining hs hd he hh hk hj ha (x.complete_iff.mp hx)

#print axioms Solved.join
#print axioms Solved.empty
#print axioms Solved.finish
end Gruppen2048.Binary.Fourth.Layer.Orb
