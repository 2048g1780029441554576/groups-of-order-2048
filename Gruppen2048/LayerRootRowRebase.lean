module

public import Gruppen2048.LayerRootRowTools

/-! The two certificates use only the common family and top maps. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Probe

open Third Third.Pairing Packed
variable {d e h k m t : ℕ} {A A' : Datum d e h} {r : Next A k} {r' : Next A' k}

theorem sharedRank (hs : A.s = A'.s) (ht : r.T = r'.T) (hc : r.C = r'.C)
    (hr : t ≤ Module.finrank F (LinearMap.range (equations r))) :
    t ≤ Module.finrank F (LinearMap.range (equations r')) := by
  have he : equations r = equations r' := by
    apply LinearMap.ext
    intro x
    funext a b
    change test r x a b = test r' x a b
    rw [test,test,ht,hc,hs]
  rwa [← he]

theorem sharedImage {G : Grid d k m} {js : List ℕ}
    (hs : A.s = A'.s) (ht : r.T = r'.T) (hc : r.C = r'.C)
    (hj : G.Cert (J A.s 1 r.T r.C) js) : G.Cert (J A'.s 1 r'.T r'.C) js := by
  rwa [← hs,← ht,← hc]

theorem readMaps (r : Next A k) (r' : Next A' k)
    (ht : ∀ (i : Fin (2^h)) j, r.T (unpack h i.val) j = r'.T (unpack h i.val) j)
    (hc : ∀ (i : Fin (2^d)) (u : Fin (2^h)) j,
      r.C (unpack d i.val) (unpack h u.val) j = r'.C (unpack d i.val) (unpack h u.val) j) :
    r.T = r'.T ∧ r.C = r'.C := by
  constructor
  · apply LinearMap.ext
    intro w
    obtain ⟨i,rfl⟩ := (unpack_bijective h).2 w
    exact funext (ht i)
  · apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    obtain ⟨i,rfl⟩ := (unpack_bijective d).2 v
    obtain ⟨j,rfl⟩ := (unpack_bijective h).2 w
    exact funext (hc i j)

#print axioms readMaps
#print axioms sharedRank
#print axioms sharedImage
end Gruppen2048.Binary.Fourth.Layer.Probe
