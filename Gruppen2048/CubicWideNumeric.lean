module

public import Gruppen2048.CubicWideThreeMove
public import Gruppen2048.CubicWideLower
public import Gruppen2048.Substitution6

/-! Numerical evaluation of one complementary block at height three.
The list of motion columns is shared by all changes of the same parent. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

def columns (r n : ℕ) (as cs : List ℕ) (b : ℕ) : List ℕ :=
  (List.range (r+n)).map fun i =>
    if i < r then as[i]! ^^^ (((b >>> (n*i)) % 2^n) <<< r)
    else cs[i-r]! <<< r

def value (r n m : ℕ) (ps : Places) (ms as cs zs : List ℕ) (b : ℕ) : ℕ :=
  linearValue (3*m) (differences 3 m ps (transpose (r+n) (columns r n as cs b)) zs ++ ms)

def sample (r n m : ℕ) (ps : Places) (ms as cs zs ws : List ℕ) (i : ℕ) : ℕ :=
  value r n m ps ms as cs zs (applyBits ws i)

def subtotal (r n m : ℕ) (ps : Places) (ms as cs zs ws : List ℕ) : ℕ :=
  ((List.range (2^ws.length)).map (sample r n m ps ms as cs zs ws)).sum

def weight (r n k value : ℕ) := 2^(r*n) * value / 2^k

end Gruppen2048.Binary.Third.Wide.Three
