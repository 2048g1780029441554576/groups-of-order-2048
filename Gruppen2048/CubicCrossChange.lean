module

public import Gruppen2048.CubicDefect
public import Gruppen2048.CubicSplit
public import Mathlib.Tactic.Abel

/-! Sind zwei quadratische Abbildungen durch lineare Äquivalenzen
ineinander überführbar, so unterscheiden sich die zugehörigen Kreuzterme
nur um einen normierten Korand. Die Differenz der Kreuzterme ist nämlich
bilinear, also ein Kozykel, und verschwindet auf der Diagonale. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Verträglichkeit der quadratischen Abbildungen liefert einen
Schnittwechsel zwischen den transportierten Kreuztermen. -/
theorem cross_change (s s' : Family d e) (P : Vec d ≃ₗ[F] Vec d)
    (Q : Vec e ≃ₗ[F] Vec e) (hq : ∀ x, Q (quad s x) = quad s' (P x)) :
    ∃ l : Vec d → Vec e, l 0 = 0 ∧
      ∀ x y, Q (cross s x y) + l (x+y) = l x + l y + cross s' (P x) (P y) := by
  -- Kreuzterme verschwinden, sobald ein Argument null ist.
  have hz : ∀ (t : Family d e) (y : Vec d), cross t 0 y = 0 := by
    intro t y
    simp only [cross,Pi.zero_apply,zero_mul,zero_smul,Finset.sum_const_zero]
  have hw : ∀ (t : Family d e) (x : Vec d), cross t x 0 = 0 := by
    intro t x
    simp only [cross,Pi.zero_apply,mul_zero,zero_smul,Finset.sum_const_zero]
  -- Die Differenz der Kreuzterme ist in beiden Argumenten normiert.
  have hl : ∀ x : Vec d, Q (cross s 0 x) - cross s' (P 0) (P x) = 0 := by
    intro x
    simp only [hz,map_zero,sub_zero]
  have hr : ∀ x : Vec d, Q (cross s x 0) - cross s' (P x) (P 0) = 0 := by
    intro x
    simp only [hw,map_zero,sub_zero]
  -- Die Kozykelbedingung folgt aus der Biadditivität.
  have ha : ∀ x y z : Vec d,
      (Q (cross s x y) - cross s' (P x) (P y)) +
          (Q (cross s (x+y) z) - cross s' (P (x+y)) (P z)) =
        (Q (cross s y z) - cross s' (P y) (P z)) +
          (Q (cross s x (y+z)) - cross s' (P x) (P (y+z))) := by
    intro x y z
    simp only [map_add,cross_split_left,cross_split_right]
    abel
  -- Auf der Diagonale stehen genau die quadratischen Abbildungen.
  have hd : ∀ x : Vec d, Q (cross s x x) - cross s' (P x) (P x) = 0 :=
    fun x => sub_eq_zero.mpr (hq x)
  obtain ⟨l,h0,h1⟩ := split_diagonal (d := d) (h := e)
    (fun x y => Q (cross s x y) - cross s' (P x) (P y)) hl hr ha hd
  refine ⟨l,h0,fun x y => ?_⟩
  have hx : Q (cross s x y) - cross s' (P x) (P y) + l (x+y) = l x + l y := h1 x y
  -- Der abgezogene Kreuzterm wird auf die rechte Seite gebracht.
  rw [sub_add_eq_add_sub,sub_eq_iff_eq_add] at hx
  exact hx

end Gruppen2048.Binary.Third
