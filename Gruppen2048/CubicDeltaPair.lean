module

public import Gruppen2048.CubicBase

/-! Die Diagonale eines normierten 2-Kozyklus. Für eine zentrale Erweiterung
elementarabelscher Gruppen beschreibt `x ↦ c x x` das Quadrieren und
`pairPolar c` den Kommutator. Gezeigt wird, dass die Diagonale quadratisch
ist und dass `pairPolar c` ihre biadditive Polarform ist. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Die Polarform eines Kozyklus: seine Symmetrisierung. -/
def pairPolar (c : Cochain d h) (x y : Vec d) : Vec h := c x y + c y x

/-- In Charakteristik zwei wechselt ein Summand ohne Vorzeichen die Seite. -/
theorem pair_move {a b s : Vec h} (e : a + b = s) : b = a + s := by
  rw [← e, ← add_assoc, twice a, zero_add]

/-- Die Polarform ist symmetrisch. -/
theorem pairPolar_comm (c : Cochain d h) (x y : Vec d) :
    pairPolar c x y = pairPolar c y x := by
  unfold pairPolar
  exact add_comm _ _

/-- Die Polarform ist alternierend. -/
theorem pairPolar_self (c : Cochain d h) (x : Vec d) : pairPolar c x x = 0 := by
  unfold pairPolar
  exact twice _

/-- Die Diagonale einer Summe. Benötigt werden nur die Kozyklusbedingung
und die Normierung im linken Argument. -/
theorem pair_diag (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hl : ∀ x, c 0 x = 0) (x y : Vec d) :
    c (x+y) (x+y) = c x x + c y y + pairPolar c x y := by
  have e : y + (x+y) = x := by
    rw [add_comm x y, ← add_assoc, twice y, zero_add]
  -- Kozyklusbedingung für das Tripel (x, y, x+y)
  have h1 := ha x y (x+y)
  rw [e] at h1
  -- Kozyklusbedingung für das Tripel (y, y, x)
  have h2 := ha y y x
  rw [twice y, hl, add_zero, add_comm y x] at h2
  have hs : c (x+y) (x+y) = c x y + (c y (x+y) + c x x) := pair_move h1
  have hk : c y (x+y) = c y x + c y y := pair_move h2.symm
  unfold pairPolar
  rw [hs, hk]
  abel

/-- Additivität der Polarform im linken Argument. Eine Normierung des
Kozyklus ist hierfür nicht erforderlich. -/
theorem pairPolar_add_left (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (x y z : Vec d) :
    pairPolar c (x+y) z = pairPolar c x z + pairPolar c y z := by
  have h1 := ha x y z
  have h2 := ha z x y
  rw [add_comm z x] at h2
  have h3 := ha x z y
  rw [add_comm z y] at h3
  have e1 : c (x+y) z = c x y + (c y z + c x (y+z)) := pair_move h1
  have e2 : c z (x+y) = c x y + (c z x + c (x+z) y) := pair_move h2.symm
  have e3 : c x (y+z) = c z y + (c x z + c (x+z) y) := pair_move h3.symm
  unfold pairPolar
  calc
    c (x+y) z + c z (x+y)
        = (c x y + (c y z + (c z y + (c x z + c (x+z) y))))
          + (c x y + (c z x + c (x+z) y)) := by rw [e1, e2, e3]
    _ = ((c x z + c z x) + (c y z + c z y))
          + ((c x y + c x y) + (c (x+z) y + c (x+z) y)) := by abel
    _ = (c x z + c z x) + (c y z + c z y) := by
      rw [twice (c x y), twice (c (x+z) y), add_zero, add_zero]

/-- Additivität der Polarform im rechten Argument. -/
theorem pairPolar_add_right (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (x y z : Vec d) :
    pairPolar c x (y+z) = pairPolar c x y + pairPolar c x z := by
  rw [pairPolar_comm c x (y+z), pairPolar_add_left c ha y z x,
    pairPolar_comm c y x, pairPolar_comm c z x]

/-- Die Polarform verschwindet, wenn das linke Argument null ist. -/
theorem pairPolar_zero_left (c : Cochain d h)
    (hl : ∀ x, c 0 x = 0) (hr : ∀ x, c x 0 = 0) (x : Vec d) :
    pairPolar c 0 x = 0 := by
  unfold pairPolar
  rw [hl, hr, add_zero]

/-- Die Polarform verschwindet, wenn das rechte Argument null ist. -/
theorem pairPolar_zero_right (c : Cochain d h)
    (hl : ∀ x, c 0 x = 0) (hr : ∀ x, c x 0 = 0) (x : Vec d) :
    pairPolar c x 0 = 0 := by
  rw [pairPolar_comm c x 0]
  exact pairPolar_zero_left c hl hr x

/-- Quadratische Entwicklung der Diagonale für drei Summanden: Es treten
nur Diagonalwerte und paarweise Polarterme auf. -/
theorem pair_diag_three (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hl : ∀ x, c 0 x = 0) (x y z : Vec d) :
    c (x+y+z) (x+y+z) = c x x + c y y + c z z
      + (pairPolar c x y + pairPolar c x z + pairPolar c y z) := by
  rw [pair_diag c ha hl (x+y) z, pair_diag c ha hl x y,
    pairPolar_add_left c ha x y z]
  abel

end Gruppen2048.Binary.Third
