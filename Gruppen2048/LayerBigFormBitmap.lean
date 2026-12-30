module

public import Gruppen2048.LayerBigForm

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

namespace Form

variable {a b n t v : ℕ} {u w : Wire} {ys : List (List ℕ)} {l : Rays}
  {c : List ℕ} {g : ℕ → ℕ} {M : List PQ}

abbrev Combination (n : ℕ) (u w : Wire) (c : List ℕ) (a b : ℕ) :=
  c.length = n ∧ (project c u).sq = w.sq ∧ (project c u).act = w.act ∧
    row c 0 = a ∧ row c 1 = b

abbrev Reduced (a b : ℕ) (ys : List (List ℕ)) (g : ℕ → ℕ) (v t : ℕ) :=
  flags g (ys.map (image a b)) = v ∧ largest (ys.map (image a b)) = t

theorem Combination.bitmap (hc : Combination n u w c a b)
    (hs : M.map (samples n u l) = ys) (hr : Reduced a b ys g v t) :
    Bitmap 2 w l g M v t := by
  rw [← hc.1] at hs
  unfold Bitmap
  rw [labels_project hs hc.2]
  exact hr

#print axioms Combination.bitmap

end Form


end Gruppen2048.Binary.Fourth.Layer.Big
