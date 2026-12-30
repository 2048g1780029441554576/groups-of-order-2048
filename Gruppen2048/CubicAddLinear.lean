module

public import Gruppen2048.CubicQuadratic
public import Mathlib.Tactic.Abel

/-!
# Lineare Korrekturen quadratischer Abbildungen

Addiert man zu einer binären quadratischen Abbildung eine lineare Abbildung,
so bleibt die Polarform unverändert. Die Summe besitzt daher wieder eine
Darstellung durch eine Koeffizientenmatrix mit derselben symmetrisierten
Bilinearform. Außerdem wird die zweite Differenz einer quadratischen
Abbildung an einer beliebigen Stelle berechnet.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Ein linearer Summand ändert die Polarform nicht. -/
private theorem pol_of_add_linear (a : Pair d → Vec h) (U : Vec d →ₗ[F] Vec h)
    (q : Vec d → Vec h) (hq : ∀ x, q x = diag a x + U x) (x y : Vec d) :
    pol q x y = pol (diag a) x y := by
  change q (x + y) - q x - q y = diag a (x + y) - diag a x - diag a y
  rw [hq (x + y), hq x, hq y, map_add U x y]
  abel

/-- Jede lineare Abbildung lässt sich in die Diagonale aufnehmen, ohne die
symmetrisierte Bilinearform zu verändern. -/
theorem add_linear_diag (a : Pair d → Vec h) (U : Vec d →ₗ[F] Vec h) :
    ∃ b : Pair d → Vec h,
      (∀ x, diag b x = diag a x + U x) ∧
      (∀ x y, bil b x y + bil b y x = bil a x y + bil a y x) := by
  -- Die Summe wird als undurchsichtige Funktion mit ihrer Gleichung eingeführt.
  obtain ⟨q, hq⟩ : ∃ q : Vec d → Vec h, ∀ x, q x = diag a x + U x :=
    ⟨fun x ↦ diag a x + U x, fun _ ↦ rfl⟩
  have hp : ∀ x y, pol q x y = pol (diag a) x y := pol_of_add_linear a U q hq
  have hzero : q 0 = 0 := by
    have ha : diag a 0 = 0 := by simp [diag, bil]
    rw [hq 0, ha, map_zero U, add_zero]
  have hadd : ∀ x y z, pol q (x + y) z = pol q x z + pol q y z := by
    intro x y z
    rw [hp (x + y) z, hp x z, hp y z]
    exact pol_diag_add a x y z
  -- Die Rekonstruktion liefert die gesuchte Koeffizientenmatrix.
  have hb : diag (columns q) = q := reconstruct q hzero hadd
  refine ⟨columns q, ?_, ?_⟩
  · intro x
    exact (congrFun hb x).trans (hq x)
  · intro x y
    calc
      bil (columns q) x y + bil (columns q) y x
          = pol (diag (columns q)) x y := (pol_diag (columns q) x y).symm
      _ = pol q x y := by rw [hb]
      _ = pol (diag a) x y := hp x y
      _ = bil a x y + bil a y x := pol_diag a x y

/-- Die zweite Differenz der Diagonale ist an jeder Stelle `w` durch die
symmetrisierte Bilinearform gegeben. -/
theorem diag_second (a : Pair d → Vec h) (w x y : Vec d) :
    diag a (w + x + y) + diag a w =
      diag a (w + x) + diag a (w + y) + (bil a x y + bil a y x) := by
  -- Additivität der Polarform im ersten Argument, ausgeschrieben.
  have hs : diag a (w + x + y) - diag a (w + x) - diag a y =
      (diag a (w + y) - diag a w - diag a y) + (bil a x y + bil a y x) := by
    rw [← pol_diag a x y]
    exact pol_diag_add a w x y
  calc
    diag a (w + x + y) + diag a w
        = (diag a (w + x + y) - diag a (w + x) - diag a y) +
            (diag a (w + x) + diag a y + diag a w) := by abel
    _ = ((diag a (w + y) - diag a w - diag a y) + (bil a x y + bil a y x)) +
            (diag a (w + x) + diag a y + diag a w) := by rw [hs]
    _ = diag a (w + x) + diag a (w + y) + (bil a x y + bil a y x) := by abel

end Gruppen2048.Binary.Third
