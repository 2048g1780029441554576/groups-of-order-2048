module

public import Gruppen2048.CubicMomentMain

/-! Alle Unterräume von 𝔽₂ⁿ für n ≤ 4. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

set_option maxRecDepth 100000

def spaces0 : List (List ℕ) := [[]]

theorem spaces0_good : goodSpaces 0 spaces0 = true := by decide +kernel

def spaces1 : List (List ℕ) := [[],
  [1]]

theorem spaces1_good : goodSpaces 1 spaces1 = true := by decide +kernel

def spaces2 : List (List ℕ) := [[],
  [1],
  [2],
  [3],
  [1, 2]]

theorem spaces2_good : goodSpaces 2 spaces2 = true := by decide +kernel

def spaces3 : List (List ℕ) := [[],
  [1],
  [2],
  [3],
  [1, 2],
  [4],
  [5],
  [1, 4],
  [6],
  [2, 4],
  [5, 6],
  [7],
  [3, 4],
  [5, 2],
  [1, 6],
  [1, 2, 4]]

theorem spaces3_good : goodSpaces 3 spaces3 = true := by decide +kernel

def spaces4 : List (List ℕ) := [[],
  [1],
  [2],
  [3],
  [1, 2],
  [4],
  [5],
  [1, 4],
  [6],
  [2, 4],
  [5, 6],
  [7],
  [3, 4],
  [5, 2],
  [1, 6],
  [1, 2, 4],
  [8],
  [9],
  [1, 8],
  [10],
  [2, 8],
  [9, 10],
  [11],
  [3, 8],
  [9, 2],
  [1, 10],
  [1, 2, 8],
  [12],
  [4, 8],
  [9, 12],
  [10, 12],
  [11, 12],
  [13],
  [5, 8],
  [9, 4],
  [13, 10],
  [13, 6],
  [1, 12],
  [1, 4, 8],
  [1, 10, 12],
  [14],
  [6, 8],
  [9, 14],
  [10, 4],
  [5, 14],
  [2, 12],
  [2, 4, 8],
  [9, 2, 12],
  [13, 14],
  [9, 10, 4],
  [5, 6, 8],
  [15],
  [7, 8],
  [9, 6],
  [5, 10],
  [11, 4],
  [3, 12],
  [9, 10, 12],
  [3, 4, 8],
  [13, 2],
  [5, 2, 8],
  [9, 2, 4],
  [1, 14],
  [1, 6, 8],
  [1, 10, 4],
  [1, 2, 12],
  [1, 2, 4, 8]]

theorem spaces4_good : goodSpaces 4 spaces4 = true := by decide +kernel


end Gruppen2048.Binary.Third.Moment
