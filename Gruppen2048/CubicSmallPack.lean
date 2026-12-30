module

public import Gruppen2048.CubicFoldPeel

/-! Simultaneous binary elimination with a guard bit above each column.
The entries of a packed word belong to independent affine systems. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

def ones (n k : ℕ) := ((1 <<< ((n+1)*k)) - 1) / ((1 <<< (n+1)) - 1)

def mask (n guard z : ℕ) :=
  let flags := z &&& guard
  flags - (flags >>> n)

def step (n guard x y : ℕ) :=
  let t := x ^^^ y
  y ^^^ (x &&& mask n guard ((guard + y) - t))

def twice (n guard x z : ℕ) :=
  z + (z &&& mask n guard (guard - x))

def solve (n unit guard : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => unit
  | _+1, [] => unit
  | k+1, x::xs => twice n guard x (solve n unit guard k (xs.map (step n guard x)))

def accumulate (n z : ℕ) := z % ((1 <<< (n+1)) - 1)

def mix : List ℕ → List ℕ → ℕ
  | x::xs, y::ys => (x*y) ^^^ mix xs ys
  | _, _ => 0

def batched (n k r : ℕ) (cols : List ℕ) :=
  let unit := ones n k
  let z := solve n unit (unit <<< n) cols.length cols
  accumulate n z * 2^r / 2^cols.length

def batch (n k r : ℕ) (ms : List ℕ) (cols : List (List ℕ)) :=
  batched n k r (cols.map (mix ms))

end Gruppen2048.Binary.Third.Small.Packed
