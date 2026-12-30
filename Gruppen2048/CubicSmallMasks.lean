module

public import Gruppen2048.CubicSmallAffineBatch

/-! Compact descriptions of all binary matrices in a pivot chart.
A cell code is zero, one, or the index of a free bit plus two. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

def stripe (n q j : ℕ) :=
  let p := (1 : ℕ) <<< ((n+1)*2^j)
  ones n (2^q) / (p+1) * p

def cell (n q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => ones n (2^q)
  | j+2 => stripe n q j

def column (n m q : ℕ) : List ℕ → ℕ
  | [] => 0
  | c::cs => cell n q c + (column n m q cs <<< m)

abbrev Chart := ℕ × List (List ℕ)

def charts (n m t : ℕ) : List Chart → List ℕ
  | [] => List.replicate t 0
  | (q,cs)::xs =>
    cs.zipWith (fun c z => column n m q c + (z <<< ((n+1)*2^q))) (charts n m t xs)

end Gruppen2048.Binary.Third.Small.Packed
