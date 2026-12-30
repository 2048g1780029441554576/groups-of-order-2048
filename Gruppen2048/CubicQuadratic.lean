module

public import Gruppen2048.CubicDeltaPair
public import Gruppen2048.Quadratic

/-!
# Die Diagonale eines normierten 2-Kozyklus als quadratische Abbildung

Die Polarform der Diagonale `x ↦ c x x` ist `pairPolar c`, also biadditiv.
Damit besitzt die Diagonale genau eine Koeffizientenmatrix. Eine Rangbedingung
an die Matrix wird nicht vorausgesetzt. Die Koeffizienten sind explizit: Auf
der Diagonale stehen die Quadrate der Einheitsvektoren, darüber ihre
Kommutatoren.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Die Diagonaleinträge der Koeffizientenmatrix sind die Werte auf den
Einheitsvektoren. -/
theorem columns_same (q : Vec d → Vec h) (i : Fin d) :
    columns q ⟨(i, i), le_refl i⟩ = q (unit i) := by
  simp [columns]

/-- Oberhalb der Diagonale stehen die Werte der Polarform. -/
theorem columns_lt (q : Vec d → Vec h) (i j : Fin d) (hij : i < j) :
    columns q ⟨(i, j), hij.le⟩ = pol q (unit i) (unit j) := by
  simp [columns, hij.ne]

/-- Die Koeffizienten lassen sich aus der quadratischen Abbildung ablesen:
`columns` ist linksinvers zu `diag`. -/
theorem columns_diag (a : Pair d → Vec h) : columns (diag a) = a := by
  funext p
  obtain ⟨⟨i, j⟩, hp⟩ := p
  by_cases e : i = j
  · subst e
    exact (columns_same (diag a) i).trans (bil_unit_le a i i (le_refl i))
  · have hij : i < j := lt_of_le_of_ne hp e
    have hpol : pol (diag a) (unit i) (unit j) = a ⟨(i, j), hij.le⟩ := by
      rw [pol_diag, bil_unit_le a i j hij.le, bil_unit_gt a j i hij, add_zero]
    exact (columns_lt (diag a) i j hij).trans hpol

/-- Eine Koeffizientenmatrix ist durch ihre quadratische Abbildung eindeutig
bestimmt, ohne Voraussetzung an den Rang. -/
theorem diag_injective {d h : ℕ} : Function.Injective (diag (d := d) (k := h)) := by
  intro a b hab
  exact (columns_diag a).symm.trans ((congrArg columns hab).trans (columns_diag b))

/-- Die Polarform der Diagonale eines Kozyklus ist seine Symmetrisierung. -/
theorem pol_pair (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hl : ∀ x, c 0 x = 0) (x y : Vec d) :
    pol (fun t : Vec d ↦ c t t) x y = pairPolar c x y := by
  change c (x+y) (x+y) - c x x - c y y = pairPolar c x y
  rw [pair_diag c ha hl x y, sub_sub, add_sub_cancel_left]

/-- Die Diagonale eines normierten Kozyklus wird aus ihren Koeffizienten
zurückgewonnen. -/
theorem pair_reconstruct (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hl : ∀ x, c 0 x = 0) :
    diag (columns (fun t : Vec d ↦ c t t)) = fun t : Vec d ↦ c t t := by
  refine reconstruct (fun t : Vec d ↦ c t t) (hl 0) ?_
  intro x y z
  rw [pol_pair c ha hl (x+y) z, pol_pair c ha hl x z, pol_pair c ha hl y z]
  exact pairPolar_add_left c ha x y z

/-- Zu jedem normierten Kozyklus gibt es genau eine Koeffizientenmatrix,
deren quadratische Abbildung die Diagonale des Kozyklus ist. -/
theorem pair_columns (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hl : ∀ x, c 0 x = 0) :
    ∃! a : Pair d → Vec h, ∀ x, diag a x = c x x := by
  refine ⟨columns (fun t : Vec d ↦ c t t),
    fun x ↦ congrFun (pair_reconstruct c ha hl) x, ?_⟩
  intro b hb
  apply diag_injective
  funext x
  exact (hb x).trans (congrFun (pair_reconstruct c ha hl) x).symm

/-- Jede Matrix, welche die Diagonale darstellt, hat als Diagonaleinträge die
Werte des Kozyklus auf den Einheitsvektoren. -/
theorem pair_coeff_same (c : Cochain d h) (a : Pair d → Vec h)
    (h1 : ∀ x, diag a x = c x x) (i : Fin d) :
    a ⟨(i, i), le_refl i⟩ = c (unit i) (unit i) :=
  (bil_unit_le a i i (le_refl i)).symm.trans (h1 (unit i))

/-- Jede Matrix, welche die Diagonale darstellt, hat oberhalb der Diagonale
die Werte der Polarform des Kozyklus als Einträge. -/
theorem pair_coeff_lt (c : Cochain d h)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hl : ∀ x, c 0 x = 0) (a : Pair d → Vec h)
    (h1 : ∀ x, diag a x = c x x) (i j : Fin d) (hij : i < j) :
    a ⟨(i, j), hij.le⟩ = pairPolar c (unit i) (unit j) := by
  have e : diag a = fun t : Vec d ↦ c t t := funext h1
  have hpol : pol (diag a) (unit i) (unit j) = a ⟨(i, j), hij.le⟩ := by
    rw [pol_diag, bil_unit_le a i j hij.le, bil_unit_gt a j i hij, add_zero]
  rw [← hpol, e]
  exact pol_pair c ha hl (unit i) (unit j)

end Gruppen2048.Binary.Third
