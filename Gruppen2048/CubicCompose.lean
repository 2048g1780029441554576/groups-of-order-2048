module

public import Gruppen2048.CubicGraded
public import Mathlib.Tactic.Abel

/-! Identität und Komposition von Isomorphismen der drei Schichten.

Graduierte Tripel `(P, Q, Z)` werden komponentenweise verkettet. Für die
Korrektur des Schnitts gilt dabei die verdrehte Regel
`x ↦ Q' (l x) + m (P x)`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N R : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup R]
    {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {J : Layers R e h}
    {B C D : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N} {k : Vec d → Vec d → R}
    {u : L.Law B t} {v : K.Law C r} {w : J.Law D k}
    {s s' s'' : Family d e}
    {P P' : Vec d ≃ₗ[F] Vec d} {Q Q' : Vec e ≃ₗ[F] Vec e}
    {Z Z' : Vec h ≃ₗ[F] Vec h}
    {f : M ≃+ N} {g : N ≃+ R} {l m : Vec d → Vec e}

/-! ## Additive Hilfssätze -/

/-- Zwei Korrekturgleichungen mit gemeinsamem Zwischenterm `c` lassen sich
zu einer einzigen Gleichung verkleben. -/
theorem add_glue {A : Type} [AddCommMonoid A] {a b n p q c x y z : A}
    (h₁ : a + b = p + q + c) (h₂ : c + n = x + y + z) :
    a + (b + n) = (p + x) + (q + y) + z := by
  calc
    a + (b + n) = (a + b) + n := (add_assoc a b n).symm
    _ = p + q + (c + n) := by rw [h₁, add_assoc (p + q) c n]
    _ = (p + x) + (q + y) + z := by
      rw [h₂]
      abel

/-- Die Diagonalkorrektur `a ↦ S a + T a` ist additiv. -/
theorem correction_add (S T : Vec e →ₗ[F] Vec h) (a b : Vec e) :
    S (a + b) + T (a + b) = (S a + T a) + (S b + T b) := by
  rw [map_add S a b, map_add T a b]
  exact add_add_add_comm _ _ _ _

/-! ## Graduierte Isomorphismen -/

/-- Die Identität ist ein graduierter Isomorphismus. -/
theorem Graded.refl (u : L.Law B t) (s : Family d e) :
    Graded u u s s (LinearEquiv.refl F (Vec d)) (LinearEquiv.refl F (Vec e))
      (LinearEquiv.refl F (Vec h)) where
  quad_eq := by
    intro x
    simp only [LinearEquiv.refl_apply]
  square_eq := by
    intro c
    simp only [LinearEquiv.refl_apply]
  action_eq := by
    intro x c
    simp only [LinearEquiv.refl_apply]

/-- Graduierte Isomorphismen lassen sich komponentenweise verketten. -/
theorem Graded.trans (a : Graded u v s s' P Q Z)
    (b : Graded v w s' s'' P' Q' Z') :
    Graded u w s s'' (P.trans P') (Q.trans Q') (Z.trans Z') where
  quad_eq := by
    intro x
    simp only [LinearEquiv.trans_apply, a.quad_eq, b.quad_eq]
  square_eq := by
    intro c
    simp only [LinearEquiv.trans_apply, a.square_eq, b.square_eq]
  action_eq := by
    intro x c
    simp only [LinearEquiv.trans_apply, a.action_eq, b.action_eq]

/-! ## Vollständige Zeugen -/

/-- Die Identität mit verschwindender Korrektur ist ein Zeuge. -/
theorem Witness.refl (u : L.Law B t) (s : Family d e) :
    Witness u u s s (LinearEquiv.refl F (Vec d)) (LinearEquiv.refl F (Vec e))
      (LinearEquiv.refl F (Vec h)) (AddEquiv.refl M) (fun _ => 0) where
  toGraded := Graded.refl u s
  inc_eq := by
    intro z
    simp only [AddEquiv.refl_apply, LinearEquiv.refl_apply]
  proj_eq := by
    intro c
    simp only [AddEquiv.refl_apply, LinearEquiv.refl_apply]
  zero := rfl
  cross_eq := by
    intro x y
    simp only [LinearEquiv.refl_apply, add_zero, zero_add]
  diag_eq := by
    intro x
    simp only [AddEquiv.refl_apply, LinearEquiv.refl_apply, map_zero,
      add_zero, zero_add]

/-- Zeugen lassen sich verketten. Die neue Korrektur besteht aus der mit `Q'`
transportierten ersten und der längs `P` zurückgezogenen zweiten Korrektur. -/
theorem Witness.trans (a : Witness u v s s' P Q Z f l)
    (b : Witness v w s' s'' P' Q' Z' g m) :
    Witness u w s s'' (P.trans P') (Q.trans Q') (Z.trans Z') (f.trans g)
      (fun x => Q' (l x) + m (P x)) where
  toGraded := Graded.trans a.toGraded b.toGraded
  inc_eq := by
    intro z
    simp only [AddEquiv.trans_apply, LinearEquiv.trans_apply, a.inc_eq, b.inc_eq]
  proj_eq := by
    intro c
    simp only [AddEquiv.trans_apply, LinearEquiv.trans_apply, a.proj_eq, b.proj_eq]
  zero := by
    simp only [a.zero, b.zero, map_zero, add_zero]
  cross_eq := by
    intro x y
    -- Die erste Kreuzgleichung wird mit `Q'` transportiert.
    have h₁ : Q' (Q (cross s x y)) + Q' (l (x + y)) =
        Q' (l x) + Q' (l y) + Q' (cross s' (P x) (P y)) := by
      simpa only [map_add] using congrArg (fun q => Q' q) (a.cross_eq x y)
    -- Die zweite Kreuzgleichung wird an den Bildern unter `P` ausgewertet.
    have h₂ := b.cross_eq (P x) (P y)
    simp only [LinearEquiv.trans_apply, map_add]
    exact add_glue h₁ h₂
  diag_eq := by
    intro x
    -- Transport der ersten Diagonalkorrektur in die dritte Erweiterung.
    have h₁ : g (K.inc (K.square (l x) + C (P x) (l x))) =
        J.inc (J.square (Q' (l x)) + D (P' (P x)) (Q' (l x))) := by
      rw [b.inc_eq, map_add Z', b.square_eq, b.action_eq]
    -- Die zweite Diagonalgleichung an der Stelle `P x`.
    have h₂ := b.diag_eq (P x)
    -- Aufspaltung der zusammengesetzten Diagonalkorrektur.
    have h₃ : J.inc (J.square (Q' (l x) + m (P x)) +
          D (P' (P x)) (Q' (l x) + m (P x))) =
        J.inc (J.square (Q' (l x)) + D (P' (P x)) (Q' (l x))) +
          J.inc (J.square (m (P x)) + D (P' (P x)) (m (P x))) := by
      rw [correction_add J.square (D (P' (P x))) (Q' (l x)) (m (P x))]
      exact map_add J.inc _ _
    simp only [AddEquiv.trans_apply, LinearEquiv.trans_apply]
    rw [a.diag_eq, map_add g, h₁, h₂, h₃]
    exact (add_assoc _ _ _).symm

end Gruppen2048.Binary.Third.Layers.Model
