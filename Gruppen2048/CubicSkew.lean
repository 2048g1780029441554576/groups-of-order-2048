module

public import Gruppen2048.CubicModel

/-!
# Der schiefe Anteil eines normierten Kozykels

Für einen normierten Kozykel `t` zu den Schichten `L` und der Wirkung `B`
betrachten wir die Schiefform `skew t x y = t x y - t y x`. Auf Vektoren mit
trivialer Wirkung ist sie biadditiv und wird von zwei annulliert. Wirkt `x`
wie die Quadratabbildung `L.square`, so bleibt die Additivität im ersten
Argument erhalten, weil sich die Korrekturterme gegenseitig aufheben.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {d e h : ℕ} {M : Type} [AddCommGroup M] {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M}

/-! ## Definition und formale Eigenschaften -/

/-- Der schiefe Anteil einer Kokette mit zwei Argumenten. -/
def skew (t : Vec d → Vec d → M) (x y : Vec d) : M := t x y - t y x

/-- Vertauschen der Argumente ändert das Vorzeichen. -/
theorem skew_swap (t : Vec d → Vec d → M) (x y : Vec d) :
    skew t x y = -skew t y x :=
  (neg_sub (t y x) (t x y)).symm

/-- Auf der Diagonalen verschwindet der schiefe Anteil. -/
theorem skew_self (t : Vec d → Vec d → M) (x : Vec d) : skew t x x = 0 :=
  sub_self (t x x)

/-- Die Abweichung von der Additivität im ersten Argument ist eine
alternierende Summe von drei Kozykelausdrücken, nämlich zu `(x, y, z)`,
`(z, x, y)` und `(x, z, y)`. Diese Identität gilt für jede Kokette. -/
theorem skew_defect (t : Vec d → Vec d → M) (x y z : Vec d) :
    skew t (x + y) z - (skew t x z + skew t y z) =
      (t x y + t (x + y) z - t x (y + z) - t y z) +
        (t z x + t (z + x) y - t z (x + y) - t x y) -
        (t x z + t (x + z) y - t x (z + y) - t z y) := by
  rw [add_comm z x, add_comm z y]
  simp only [skew]
  abel

/-! ## Auswertung der Kozykelbedingung -/

/-- Bei trivialer Wirkung von `x` gilt die unverdrehte Kozykelbedingung. -/
theorem cocycle_eq_of_zero (u : L.Law B t) (x y z : Vec d) (hx : B x = 0) :
    t x y + t (x + y) z - t x (y + z) - t y z = 0 :=
  (u.cocycle x y z).trans (by rw [hx, LinearMap.zero_apply, map_zero])

/-- Wirkt `x` wie die Quadratabbildung, so ist der Korrekturterm das Doppelte
von `t y z`. -/
theorem cocycle_eq_of_square (u : L.Law B t) (x y z : Vec d)
    (hx : B x = L.square) :
    t x y + t (x + y) z - t x (y + z) - t y z = t y z + t y z :=
  (u.cocycle x y z).trans (by rw [hx, L.dbl])

/-- Der schiefe Anteil verschwindet, wenn das erste Argument null ist. -/
theorem skew_zero_left (u : L.Law B t) (y : Vec d) : skew t 0 y = 0 := by
  simp only [skew]
  rw [u.left, u.right, sub_zero]

/-- Der schiefe Anteil verschwindet, wenn das zweite Argument null ist. -/
theorem skew_zero_right (u : L.Law B t) (x : Vec d) : skew t x 0 = 0 := by
  simp only [skew]
  rw [u.left, u.right, sub_zero]

/-! ## Biadditivität bei trivialer Wirkung -/

/-- Additivität im ersten Argument. Über die Wirkung von `y` wird nichts
vorausgesetzt. -/
theorem skew_add_left (u : L.Law B t) (x y z : Vec d)
    (hx : B x = 0) (hz : B z = 0) :
    skew t (x + y) z = skew t x z + skew t y z := by
  have h1 := cocycle_eq_of_zero u x y z hx
  have h2 := cocycle_eq_of_zero u z x y hz
  have h3 := cocycle_eq_of_zero u x z y hx
  apply sub_eq_zero.mp
  rw [skew_defect t x y z, h1, h2, h3, add_zero, sub_zero]

/-- Additivität im zweiten Argument. Die Voraussetzung an `z` dient nur der
symmetrischen Form der Aussage und wird im Beweis nicht gebraucht. -/
theorem skew_add_right (u : L.Law B t) (x y z : Vec d)
    (hx : B x = 0) (hy : B y = 0) (_hz : B z = 0) :
    skew t x (y + z) = skew t x y + skew t x z := by
  have hadd := skew_add_left u y z x hy hx
  rw [skew_swap t x (y + z), hadd, skew_swap t x y, skew_swap t x z, neg_add]

/-- Bei trivialer Wirkung wird der schiefe Anteil von zwei annulliert, auch
wenn `M` Elemente der Ordnung vier enthält. -/
theorem skew_two (u : L.Law B t) (x y : Vec d)
    (hx : B x = 0) (hy : B y = 0) :
    skew t x y + skew t x y = 0 := by
  have hadd := skew_add_left u x x y hx hy
  have hxx : x + x = 0 := twice x
  rw [hxx] at hadd
  exact hadd.symm.trans (skew_zero_left u y)

/-! ## Der affine Fall -/

/-- Wirkt `x` wie die Quadratabbildung und wirken `y` und `z` trivial, so
bleibt die Additivität im ersten Argument bestehen. Der Korrekturterm ist das
Doppelte von `skew t y z` und verschwindet nach `skew_two`. -/
theorem skew_affine (u : L.Law B t) (x y z : Vec d)
    (hx : B x = L.square) (hy : B y = 0) (hz : B z = 0) :
    skew t (x + y) z = skew t x z + skew t y z := by
  have h1 := cocycle_eq_of_square u x y z hx
  have h2 := cocycle_eq_of_zero u z x y hz
  have h3 := cocycle_eq_of_square u x z y hx
  have hcorr : (t y z + t y z) + 0 - (t z y + t z y) =
      skew t y z + skew t y z := by
    simp only [skew]
    abel
  apply sub_eq_zero.mp
  rw [skew_defect t x y z, h1, h2, h3, hcorr]
  exact skew_two u y z hy hz

end Gruppen2048.Binary.Third.Layers
