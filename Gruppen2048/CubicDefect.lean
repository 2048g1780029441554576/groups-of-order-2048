module

public import Gruppen2048.CubicExtension
public import Mathlib.Tactic.Ring

/-! Der Defekt einer dreistufigen Erweiterung ist dreilinear. Seine
Obstruktion lässt sich durch die Kreuzterme und die quadratische Abbildung
der zweiten Schicht ausdrücken. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- Eine Zerlegung des Skalars überträgt sich auf das skalare Vielfache. -/
theorem smul_split {a b c : F} (v : Vec h) (u : a = b + c) :
    a • v = b • v + c • v := by
  rw [u,add_smul]

/-- Additivität der Kreuzterme im ersten Argument. -/
theorem cross_split_left (s : Family d e) (x x' y : Vec d) :
    cross s (x+x') y = cross s x y + cross s x' y := by
  simp only [cross,Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact smul_split _ (by ring)

/-- Additivität der Kreuzterme im zweiten Argument. -/
theorem cross_split_right (s : Family d e) (x y y' : Vec d) :
    cross s x (y+y') = cross s x y + cross s x y' := by
  simp only [cross,Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact smul_split _ (by ring)

/-- Eine lineare Abbildung wirkt auf die Kreuzterme koeffizientenweise. -/
theorem linear_cross (s : Family d e) (S : Vec e →ₗ[F] Vec h) (x y : Vec d) :
    S (cross s x y) =
      ∑ p : Pair d, (x p.val.1 * y p.val.2) • S (coeff s p) := by
  simp only [cross,map_sum,map_smul]

/-- Der Anteil der Quadratabbildung ist dreilinear. -/
theorem beta_tri (s : Family d e) (S : Vec e →ₗ[F] Vec h) : IsTri (beta s S) := by
  constructor
  · intro x x' y z
    simp only [beta,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact smul_split _ (by ring)
  · intro x y y' z
    simp only [beta,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact smul_split _ (by ring)
  · intro x y z z'
    simp only [beta,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact smul_split _ (by ring)

/-- Der Anteil der Wirkung ist dreilinear. -/
theorem cup_tri (s : Family d e) (B : ActionData d e h) : IsTri (cup s B) := by
  constructor
  · intro x x' y z
    change B (x+x') (cross s y z) = B x (cross s y z) + B x' (cross s y z)
    rw [map_add,LinearMap.add_apply]
  · intro x y y' z
    change B x (cross s (y+y') z) = B x (cross s y z) + B x (cross s y' z)
    rw [cross_split_left,map_add]
  · intro x y z z'
    change B x (cross s y (z+z')) = B x (cross s y z) + B x (cross s y z')
    rw [cross_split_right,map_add]

/-- Der gesamte Defekt ist dreilinear. -/
theorem defect_tri (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) :
    IsTri (defect s S B) :=
  IsTri.add (beta_tri s S) (cup_tri s B)


/-- Die Koeffizientenidentität für ein einzelnes Indexpaar. Dabei stehen
`xi`, `yi`, `xj`, `yj` für die Koordinaten von `x` und `y` an den beiden
Stellen des Paares. -/
theorem beta_coefficient : ∀ xi yi xj yj : F,
    (xi * xi * yj + xi * xj * yj) + (xi * yi * xj + xi * yj * xj)
      + (yi * xi * xj + yi * xj * xj) = xi * yj + yi * xj := by
  decide

/-- Die Obstruktion des Anteils der Quadratabbildung. -/
theorem beta_obstruction (s : Family d e) (S : Vec e →ₗ[F] Vec h) (x y : Vec d) :
    obstruction (beta s S) x y = S (cross s x y + cross s y x) := by
  rw [map_add,linear_cross s S x y,linear_cross s S y x]
  simp only [obstruction,beta]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := congrArg (fun t : F => t • S (coeff s p))
    (beta_coefficient (x p.val.1) (y p.val.1) (x p.val.2) (y p.val.2))
  simpa only [add_smul] using hp

/-- Die Obstruktion des Anteils der Wirkung. -/
theorem cup_obstruction (s : Family d e) (B : ActionData d e h) (x y : Vec d) :
    obstruction (cup s B) x y =
      B x (cross s x y + cross s y x) + B y (quad s x) := by
  change B x (cross s x y) + B x (cross s y x) + B y (cross s x x) =
    B x (cross s x y + cross s y x) + B y (cross s x x)
  rw [map_add]

/-- Hauptsatz: Die Obstruktion des Defekts in geschlossener Form. -/
theorem defect_obstruction (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (x y : Vec d) :
    obstruction (defect s S B) x y =
      S (cross s x y + cross s y x)
        + (B x (cross s x y + cross s y x) + B y (quad s x)) := by
  change obstruction (beta s S + cup s B) x y = _
  rw [obstruction_add,beta_obstruction,cup_obstruction]

end Gruppen2048.Binary.Third
