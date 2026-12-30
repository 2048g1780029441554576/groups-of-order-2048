module

public import Gruppen2048.ExactTwo

/-! Class sum on the kernel of the nonzero character. A marked line
has three refinement orbits. A stable plane has four, two or one fixed
refinements according to its induced automorphism. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

def marks (a b c : ℕ) :=
  3*(a-1) + 4*((a-1)*(a-2)/6) + (b-a) + (c-1)/3

def kernelSize (d : ℕ) (g : List ℕ) (p : List Bool) : ℕ :=
  2 ^ probeNumber d g p

def cell (d m : ℕ) (g s : List ℕ) :=
  2 ^ (m - bitRank (system m s [1])) *
    marks (kernelSize d g [true]) (kernelSize d g [true,false]) (kernelSize d g [true,true])

def mass (d m : ℕ) (gs ss : List (List ℕ)) (ws : List ℕ) :=
  (((gs.zip ss).zip ws).map (fun x => x.2 * cell d m x.1.1 x.1.2)).sum

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mass6 : mass 6 21 matrices6 sub6 weights6 = 4031741952000 := by decide +kernel

theorem pilot : mass 6 21 matrices6 sub6 weights6 / frames 6 6 = 200 := by
  rw [mass6]
  decide +kernel

end Gruppen2048.Binary.Fourth.Flat
