module

public import Gruppen2048.QuarticFlatJointValue

/-! Checking a batch of contributions with fixed frame and radical action. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing

def blocks (n k x : ℕ) :=
  (List.range k).map fun i => (x >>> (i*n)) % 2^n

def atWord (d m r k : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (js as : List ℕ)
    (pos neg : List TestWord) (z : ℕ) :=
  cell d m r k ps gs c js as (blocks (d+1) k z) pos neg

def Batch (d m r k : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (js as : List ℕ)
    (pos neg : List TestWord) (xs vs : List ℕ) :=
  xs.map (atWord d m r k ps gs c js as pos neg) = vs

instance (d m r k : ℕ) (ps : Places) (gs : List ℕ) (c : ℕ) (js as : List ℕ)
    (pos neg : List TestWord) (xs vs : List ℕ) :
    Decidable (Batch d m r k ps gs c js as pos neg xs vs) :=
  inferInstanceAs (Decidable (xs.map (atWord d m r k ps gs c js as pos neg) = vs))

theorem join {α : Type} {f : α → ℕ} {a b : List α} {x y : List ℕ}
    (h : a.map f = x) (g : b.map f = y) : (a ++ b).map f = x ++ y := by
  rw [List.map_append,h,g]

end Gruppen2048.Binary.Fourth.Flat.Joint
