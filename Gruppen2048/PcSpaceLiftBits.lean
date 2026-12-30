module

public import Gruppen2048.PcSpaceLiftSystem
public import Gruppen2048.PcSpaceLiftFiber
public import Gruppen2048.ProbeBits
import Mathlib.Tactic.FinCases

/-! Die Spalten des Gleichungssystems eines Schnitts werden blockweise gespeichert. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d k n m : ℕ}

def joinBits (n a b : ℕ) := a ^^^ (b <<< n)

def joinVec {n m : ℕ} (a : Vec n) (b : Vec m) : Vec (n+m) := Fin.append a b

def threeBits (n : ℕ) (f : ℕ → ℕ) :=
  joinBits n (f 0) (joinBits n (f 1) (f 2))

abbrev LiftOut (d : ℕ) := (Fin 3 → Vec 3) × (Fin 3 → Vec d)

abbrev outSize (d : ℕ) := (d+3) + ((d+3) + (d+3))

def joinOut (y : LiftOut d) : Vec (outSize d) :=
  joinVec (joinVec (y.2 0) (y.1 0)) (joinVec (joinVec (y.2 1) (y.1 1)) (joinVec (y.2 2) (y.1 2)))

def liftUnit (j : Fin k) (s : Fin d) : Fin k → Vec d :=
  fun i => if i = j then unit s else 0

def liftBlock (d : ℕ) (p c t : List ℕ) (j s i : ℕ) :=
  joinBits d ((if i = j then c[s]! else 0) ^^^ (if (t[i]!).testBit j then 2^s else 0))
    (if i = j then p[s]! else 0)

def liftBits (d : ℕ) (p c t : List ℕ) (j s : ℕ) :=
  threeBits (d+3) (liftBlock d p c t j s)

def liftGoal (d : ℕ) := threeBits (d+3) (fun i => (2^i) <<< d)

def liftList (d : ℕ) (p c t : List ℕ) : List ℕ :=
  (List.range 3).flatMap (fun j => (List.range d).map (liftBits d p c t j))

def liftNumber (d : ℕ) (p c t : List ℕ) : ℕ :=
  let ls := liftList d p c t
  2 ^ (3*d + 1 - bitRank (liftGoal d :: ls)) - 2 ^ (3*d - bitRank ls)

end Gruppen2048.Binary.Space
