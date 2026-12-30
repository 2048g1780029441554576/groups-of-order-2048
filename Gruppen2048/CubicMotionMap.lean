module

public import Gruppen2048.CubicMotion
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Tactic.Abel

/-!
# Die Bewegung als lineare Abbildung

Die Verschiebung der quadratischen Daten hängt linear vom Paar (U,T) ab.
Ihre Koeffizienten bilden daher einen Unterraum, das Bild von `motionMap`.
Zwei Koeffizientenmatrizen unterscheiden sich genau dann um ein Element
dieses Unterraums, wenn ihre quadratischen Abbildungen durch ein Paar (U,T)
ineinander überführt werden.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- Die quadratische Abbildung ist additiv in den Koeffizienten. -/
theorem diag_add (a b : Pair d → Vec h) (x : Vec d) :
    diag (a + b) x = diag a x + diag b x := by
  simp only [diag, bil, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Zu verschwindenden Koeffizienten gehört die Nullabbildung. -/
theorem diag_zero (x : Vec d) : diag (0 : Pair d → Vec h) x = 0 := by
  simp only [diag, bil, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

/-- Die quadratische Abbildung einer Differenz von Koeffizienten. -/
theorem diag_sub (a b : Pair d → Vec h) (x : Vec d) :
    diag (a - b) x = diag a x - diag b x := by
  apply eq_sub_of_add_eq
  rw [← diag_add, sub_add_cancel]

/-- Die Koeffizienten der Verschiebung sind additiv im Paar (U,T). -/
theorem columns_motion_add (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U U' : Vec e →ₗ[F] Vec h)
    (T T' : Vec d →ₗ[F] Vec e) :
    columns (motion s S B (U + U') (T + T')) =
      columns (motion s S B U T) + columns (motion s S B U' T') := by
  apply diag_injective
  funext x
  rw [motion_diag, diag_add, motion_diag, motion_diag, motion_add]

/-- Die Koeffizienten der Verschiebung sind homogen im Paar (U,T).
Über dem Körper mit zwei Elementen genügen die Skalare 0 und 1. -/
theorem columns_motion_smul (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (c : F) (U : Vec e →ₗ[F] Vec h)
    (T : Vec d →ₗ[F] Vec e) :
    columns (motion s S B (c • U) (c • T)) =
      c • columns (motion s S B U T) := by
  rcases scalar_cases c with rfl | rfl
  · simp only [zero_smul]
    apply diag_injective
    funext x
    rw [motion_diag, motion_zero, diag_zero]
  · simp only [one_smul]

/-- Die Bewegung als lineare Abbildung vom Raum der Paare (U,T) in den Raum
der Koeffizientenmatrizen. -/
def motionMap (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) :
    ((Vec e →ₗ[F] Vec h) × (Vec d →ₗ[F] Vec e)) →ₗ[F] (Pair d → Vec h) where
  toFun p := columns (motion s S B p.1 p.2)
  map_add' p q := columns_motion_add s S B p.1 q.1 p.2 q.2
  map_smul' c p := columns_motion_smul s S B c p.1 p.2

/-- Die Werte von `motionMap` sind die Koeffizienten der Verschiebung. -/
theorem motionMap_apply (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e) :
    motionMap s S B (U, T) = columns (motion s S B U T) := rfl

/-- Die quadratische Abbildung zu `motionMap` ist die Verschiebung selbst. -/
theorem diag_motionMap (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e) :
    diag (motionMap s S B (U, T)) = motion s S B U T := by
  rw [motionMap_apply, motion_diag]

/-- In Charakteristik zwei ist jeder Vektor zu sich selbst invers. -/
private theorem vec_add_self (v : Vec h) : v + v = 0 := by
  exact twice v

/-- Umstellung der Bewegungsgleichung in Charakteristik zwei. -/
private theorem motion_shift_iff (p q u w : Vec h) :
    u + w = p - q ↔ p + u = w + q := by
  constructor
  · intro hyp
    have hp : u + w + q = p := eq_sub_iff_add_eq.mp hyp
    calc
      p + u = (u + w + q) + u := by rw [hp]
      _ = (u + u) + (w + q) := by abel
      _ = w + q := by rw [vec_add_self u, zero_add]
  · intro hyp
    apply eq_sub_iff_add_eq.mpr
    calc
      u + w + q = u + (w + q) := add_assoc u w q
      _ = u + (p + u) := by rw [hyp]
      _ = (u + u) + p := by abel
      _ = p := by rw [vec_add_self u, zero_add]

/-- Zwei Koeffizientenmatrizen liegen genau dann in derselben Nebenklasse
des Bildes von `motionMap`, wenn ein Paar (U,T) ihre quadratischen
Abbildungen ineinander überführt. -/
theorem motion_mem (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) (a b : Pair d → Vec h) :
    a - b ∈ LinearMap.range (motionMap s S B) ↔
      ∃ (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e), ∀ x : Vec d,
        diag a x + U (quad s x) = S (T x) + B x (T x) + diag b x := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨⟨U, T⟩, hUT⟩
    refine ⟨U, T, fun x => ?_⟩
    have hc : columns (motion s S B U T) = a - b := hUT
    have hx : motion s S B U T x = diag a x - diag b x := by
      rw [← diag_sub, ← hc, motion_diag]
    exact (motion_shift_iff (diag a x) (diag b x) (U (quad s x))
      (S (T x) + B x (T x))).mp hx
  · rintro ⟨U, T, hUT⟩
    refine ⟨(U, T), ?_⟩
    change columns (motion s S B U T) = a - b
    apply diag_injective
    funext x
    rw [motion_diag, diag_sub]
    exact (motion_shift_iff (diag a x) (diag b x) (U (quad s x))
      (S (T x) + B x (T x))).mpr (hUT x)

end Gruppen2048.Binary.Third
