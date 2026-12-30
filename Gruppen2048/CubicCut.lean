module

public import Gruppen2048.CubicGroup
public import Mathlib.Algebra.Module.Equiv.Basic

/-! Rückzug eines Kozykels der dritten Schicht entlang eines Wechsels der
Schnitte. Ein Automorphismus `P` des Quotienten und eine Funktion `w` in den
abelschen Kern liefern einen neuen Kozykel zur zurückgezogenen Wirkung. Die
zugehörigen Erweiterungen sind durch eine explizite Bijektion verbunden, die
mit den Multiplikationen verträglich ist. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {N : Type} [AddCommGroup N] {d e h : ℕ}
variable {K : Layers N e h} {C : ActionData d e h} {r : Vec d → Vec d → N}

/-! ## Der angepasste Kozykel -/

/-- Der Kozykel `r`, zurückgezogen entlang `P` und abgeändert durch den
Schnittwechsel `w`. -/
def adjusted (K : Layers N e h) (C : ActionData d e h) (r : Vec d → Vec d → N)
    (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N) (x y : Vec d) : N :=
  w x + w y + K.inc (C (P x) (K.proj (w y))) + r (P x) (P y) - w (x+y)

/-- Die Projektion des angepassten Kozykels. Der Wirkungsterm liegt in der
untersten Schicht und verschwindet daher. -/
theorem proj_adjusted (K : Layers N e h) (C : ActionData d e h)
    (r : Vec d → Vec d → N) (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N) (x y : Vec d) :
    K.proj (K.adjusted C r P w x y) =
      K.proj (w x) + K.proj (w y) + K.proj (r (P x) (P y)) - K.proj (w (x+y)) := by
  simp only [adjusted, map_add, map_sub, K.proj_inc, add_zero]

/-- Die Kozykelbedingung bleibt beim Schnittwechsel erhalten. Eine Normierung
von `w` wird hier nicht benötigt. -/
theorem adjusted_law (v : K.Law C r) (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N)
    (x y z : Vec d) :
    K.adjusted C r P w x y + K.adjusted C r P w (x+y) z
      - K.adjusted C r P w x (y+z) - K.adjusted C r P w y z
      = K.inc (C (P x) (K.proj (K.adjusted C r P w y z))) := by
  -- Die Kozykelbedingung von `r` an den Bildern unter `P`.
  have hc : r (P x) (P y) + r (P x + P y) (P z) - r (P x) (P y + P z) - r (P y) (P z)
      = K.inc (C (P x) (K.proj (r (P y) (P z)))) :=
    v.cocycle (P x) (P y) (P z)
  -- Aufgelöst nach dem zweiten Summanden.
  have hr : r (P x + P y) (P z)
      = K.inc (C (P x) (K.proj (r (P y) (P z)))) + r (P x) (P y + P z)
        + r (P y) (P z) - r (P x) (P y) := by
    rw [← hc]
    abel
  have hw : w (x+y+z) = w (x+(y+z)) := by rw [add_assoc]
  rw [proj_adjusted]
  simp only [adjusted, map_add, map_sub, LinearMap.add_apply, hw]
  rw [hr]
  abel

/-- Für normiertes `w` ist der angepasste Kozykel links normiert. -/
theorem adjusted_zero_left (v : K.Law C r) (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N)
    (h0 : w 0 = 0) (y : Vec d) : K.adjusted C r P w 0 y = 0 := by
  simp only [adjusted, map_zero, LinearMap.zero_apply, v.left, h0, zero_add,
    add_zero, sub_self]

/-- Für normiertes `w` ist der angepasste Kozykel rechts normiert. -/
theorem adjusted_zero_right (v : K.Law C r) (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N)
    (h0 : w 0 = 0) (x : Vec d) : K.adjusted C r P w x 0 = 0 := by
  simp only [adjusted, map_zero, v.right, h0, add_zero, sub_self]

/-- Der angepasste Kozykel ist ein normierter Kozykel zur Wirkung, die entlang
`P` zurückgezogen wurde. -/
theorem adjusted_normalized (v : K.Law C r) (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N)
    (h0 : w 0 = 0) :
    K.Law (C.comp P.toLinearMap) (K.adjusted C r P w) where
  cocycle := by
    intro x y z
    exact adjusted_law v P w x y z
  left := adjusted_zero_left v P w h0
  right := adjusted_zero_right v P w h0

/-- Die Diagonale des angepassten Kozykels. Sie beschreibt die Quadrate der
neuen Schnittelemente. -/
theorem adjusted_diag (K : Layers N e h) (C : ActionData d e h)
    (r : Vec d → Vec d → N) (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N)
    (h0 : w 0 = 0) (x : Vec d) :
    K.adjusted C r P w x x =
      K.inc (K.square (K.proj (w x)) + C (P x) (K.proj (w x))) + r (P x) (P x) := by
  rw [adjusted, twice x, h0, sub_zero, map_add K.inc, K.dbl]

/-! ## Vergleich der Erweiterungen -/

/-- Die Bijektion der Trägermengen, die zu `P` und `w` gehört. -/
def adjustedEquiv (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N) :
    (Vec d × N) ≃ (Vec d × N) where
  toFun a := (P a.1, w a.1 + a.2)
  invFun b := (P.symm b.1, b.2 - w (P.symm b.1))
  left_inv := by
    intro a
    refine Prod.ext ?_ ?_
    · exact P.symm_apply_apply a.1
    · change w a.1 + a.2 - w (P.symm (P a.1)) = a.2
      rw [P.symm_apply_apply]
      abel
  right_inv := by
    intro b
    refine Prod.ext ?_ ?_
    · exact P.apply_symm_apply b.1
    · change w (P.symm b.1) + (b.2 - w (P.symm b.1)) = b.2
      abel

/-- Die Bijektion überführt die Multiplikation des angepassten Kozykels in die
ursprüngliche Multiplikation. -/
theorem adjustedEquiv_extension (K : Layers N e h) (C : ActionData d e h)
    (r : Vec d → Vec d → N) (P : Vec d ≃ₗ[F] Vec d) (w : Vec d → N)
    (a b : Vec d × N) :
    adjustedEquiv P w
        (K.extension (C.comp P.toLinearMap) (K.adjusted C r P w) a b)
      = K.extension C r (adjustedEquiv P w a) (adjustedEquiv P w b) := by
  refine Prod.ext ?_ ?_
  · change P (a.1 + b.1) = P a.1 + P b.1
    exact map_add P a.1 b.1
  · change w (a.1 + b.1)
        + (a.2 + b.2 + K.inc (C (P a.1) (K.proj b.2)) + K.adjusted C r P w a.1 b.1)
      = w a.1 + a.2 + (w b.1 + b.2)
        + K.inc (C (P a.1) (K.proj (w b.1 + b.2))) + r (P a.1) (P b.1)
    simp only [adjusted, map_add]
    abel

end Gruppen2048.Binary.Third.Layers
