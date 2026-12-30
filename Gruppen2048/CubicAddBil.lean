module

public import Gruppen2048.CubicModel
public import Mathlib.Tactic.Abel

/-! Verschiebung eines normierten Kozykels um eine bilineare Abbildung.
Die Koeffizienten liegen in der untersten Schicht. Wirkung und
mittlere Schicht bleiben dabei unverändert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}

/-- Der um die Bilinearform zu `a` verschobene Kozykel. -/
def shifted (L : Layers M e h) (t : Vec d → Vec d → M) (a : Pair d → Vec h)
    (x y : Vec d) : M :=
  t x y + L.inc (bil a x y)

/-- Additivität im ersten Argument. -/
private theorem shift_bil_add_left (a : Pair d → Vec h) (x y z : Vec d) :
    bil a (x + y) z = bil a x z + bil a y z := by
  simp only [bil, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

/-- Additivität im zweiten Argument. -/
private theorem shift_bil_add_right (a : Pair d → Vec h) (x y z : Vec d) :
    bil a x (y + z) = bil a x y + bil a x z := by
  simp only [bil, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private theorem shift_bil_zero_left (a : Pair d → Vec h) (x : Vec d) :
    bil a 0 x = 0 := by
  simp only [bil, Pi.zero_apply, zero_mul, zero_smul, Finset.sum_const_zero]

private theorem shift_bil_zero_right (a : Pair d → Vec h) (x : Vec d) :
    bil a x 0 = 0 := by
  simp only [bil, Pi.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero]

/-- Die Verschiebung ist in der mittleren Schicht unsichtbar. -/
theorem shifted_proj (L : Layers M e h) (t : Vec d → Vec d → M)
    (a : Pair d → Vec h) (x y : Vec d) :
    L.proj (L.shifted t a x y) = L.proj (t x y) := by
  rw [shifted, map_add, L.proj_inc, add_zero]

/-- Die Verschiebung erhält normierte Kozykel zur selben Wirkung. -/
theorem shifted_law (u : L.Law B t) (a : Pair d → Vec h) :
    L.Law B (L.shifted t a) where
  cocycle := by
    intro x y z
    have hc : t x y + t (x + y) z - t x (y + z) - t y z =
        L.inc (B x (L.proj (t y z))) := u.cocycle x y z
    rw [shifted_proj, ← hc]
    simp only [shifted, shift_bil_add_left, shift_bil_add_right, map_add]
    abel
  left := by
    intro x
    rw [shifted, shift_bil_zero_left, map_zero, u.left, add_zero]
  right := by
    intro x
    rw [shifted, shift_bil_zero_right, map_zero, u.right, add_zero]

/-- Der verschobene Kozykel liegt über derselben Familie. -/
theorem shifted_over {u : L.Law B t} (hu : Over u s) (a : Pair d → Vec h) :
    Over (shifted_law u a) s := by
  intro x y
  exact (shifted_proj L t a x y).trans (hu x y)

/-- Auf der Diagonalen wird um die quadratische Abbildung zu `a` verschoben. -/
theorem shifted_diag (L : Layers M e h) (t : Vec d → Vec d → M)
    (a : Pair d → Vec h) (x : Vec d) :
    L.shifted t a x x = t x x + L.inc (diag a x) :=
  rfl

end Gruppen2048.Binary.Third.Layers
