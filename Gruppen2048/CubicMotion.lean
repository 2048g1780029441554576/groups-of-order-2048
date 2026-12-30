module

public import Gruppen2048.CubicQuadratic
public import Gruppen2048.CubicCompatible
public import Mathlib.Tactic.Abel

/-! Die Bewegung der quadratischen Daten einer dreistufigen Erweiterung.
Ein Paar (U,T) linearer Abbildungen verschiebt die Daten um eine
quadratische Abbildung. Ihre Polarform ist biadditiv, daher ist sie durch
ihre Koeffizienten vollständig bestimmt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- Die Verschiebung der quadratischen Daten durch das Paar (U,T). -/
def motion (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e) (x : Vec d) : Vec h :=
  U (quad s x) + (S (T x) + B x (T x))

/-- Die quadratische Abbildung einer Summe zerfällt bis auf Kreuzterme. -/
theorem motion_quad_add (s : Family d e) (x y : Vec d) :
    quad s (x + y) = quad s x + quad s y + (cross s x y + cross s y x) := by
  simp only [quad, cross_split_left, cross_split_right]
  abel

/-- Die Verschiebung verschwindet im Nullvektor. -/
theorem motion_at_zero (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e) :
    motion s S B U T 0 = 0 := by
  simp only [motion, quad_zero, map_zero, add_zero]

/-- Die Polarform der Verschiebung. Der lineare Anteil S ∘ T fällt heraus. -/
theorem motion_pol (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e)
    (x y : Vec d) :
    pol (motion s S B U T) x y =
      U (cross s x y + cross s y x) + (B x (T y) + B y (T x)) := by
  simp only [pol, motion, motion_quad_add, map_add, LinearMap.add_apply]
  abel

/-- Die Polarform der Verschiebung ist im ersten Argument additiv. -/
theorem motion_pol_add (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e)
    (x y z : Vec d) :
    pol (motion s S B U T) (x + y) z =
      pol (motion s S B U T) x z + pol (motion s S B U T) y z := by
  simp only [motion_pol, cross_split_left, cross_split_right, map_add,
    LinearMap.add_apply]
  abel

/-- Die Verschiebung wird aus ihren Koeffizienten zurückgewonnen. -/
theorem motion_diag (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e) :
    diag (columns (motion s S B U T)) = motion s S B U T :=
  reconstruct (motion s S B U T) (motion_at_zero s S B U T)
    (motion_pol_add s S B U T)

/-- Die Verschiebung ist punktweise additiv im Paar (U,T). -/
theorem motion_add (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U U' : Vec e →ₗ[F] Vec h)
    (T T' : Vec d →ₗ[F] Vec e) (x : Vec d) :
    motion s S B (U + U') (T + T') x =
      motion s S B U T x + motion s S B U' T' x := by
  simp only [motion, LinearMap.add_apply, map_add]
  abel

/-- Das Nullpaar bewirkt keine Verschiebung. -/
theorem motion_zero (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (x : Vec d) :
    motion s S B 0 0 x = 0 := by
  simp only [motion, LinearMap.zero_apply, map_zero, add_zero]

end Gruppen2048.Binary.Third
