module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Gruppen2048.Binary

abbrev F := ZMod 2
abbrev Vec (d : ℕ) := Fin d → F
abbrev Pair (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}
abbrev Family (d k : ℕ) := {s : Fin k → Pair d → F // LinearIndependent F s}

variable {d k : ℕ}

def coeff (s : Family d k) (p : Pair d) : Vec k := fun i => s.val i p

def cross (s : Family d k) (x y : Vec d) : Vec k :=
  ∑ p : Pair d, (x p.val.1 * y p.val.2) • coeff s p

def quad (s : Family d k) (x : Vec d) : Vec k := cross s x x

end Gruppen2048.Binary
