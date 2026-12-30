module

public import Gruppen2048.QuarticFlatCell

/-! Block evaluation of the fixed-character sums. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

def jobs (d : ℕ) (gs : List (List ℕ)) (ws : List ℕ) : List (List ℕ × ℕ × ℕ) :=
  (gs.zip ws).flatMap fun p =>
    (((List.range (2^d)).filter (fun c => c != 0 && applyBits p.1 c == c)).map
      (fun c => (p.1,c,p.2)))

def evaluate (d m : ℕ) (ps : Places) (xs : List (List ℕ × ℕ × ℕ)) : ℕ :=
  (xs.map (fun p => p.2.2 * row d m ps p.1 p.2.1)).sum

def work := jobs 6 matrices6 weights6

def block (i n : ℕ) := evaluate 6 21 places6 ((work.drop i).take n)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem block0 : block 0 4 = 89654187098112 := by decide +kernel

end Gruppen2048.Binary.Fourth.Flat.Incidence
