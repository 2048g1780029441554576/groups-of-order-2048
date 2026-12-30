module

public import Gruppen2048.LayerStable

/-! Die Fubini-Gleichung direkt für jede gelöste Faser und jedes
Stabilisatorelement. R und L werden aus den Transporten gewonnen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)

attribute [local instance] lowerGroup

local instance restGroup (r : Next A k) : AddCommGroup (Rest r) :=
  @Submodule.addCommGroup F (Params d e h k) _ Prod.instAddCommGroup _ (LinearMap.ker (shearMatrix r))

theorem rest_finite (r : Next A k) : Finite (Rest r) := by
  have : Finite (Params d e h k) := Module.finite_of_finite F
  infer_instance

theorem stable_finite : Finite (o.Stable P) := by
  have : Finite (ActionData d e k) := Module.finite_of_finite F
  have : Finite (Vec e →ₗ[F] Vec k) := Module.finite_of_finite F
  have : Finite (Lower r) := by infer_instance
  have : Finite (LowerQuot r) := Finite.of_surjective _
    (LinearMap.range (lowerMap r)).mkQ_surjective
  infer_instance

noncomputable def removed (P : Sym r) :=
  J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop P.val (onTop_exists P).choose)

abbrev Output (P : Sym r) := (Pair d → Vec k) ⧸ removed P

theorem removed_le (P : Sym r) : J A.s 1 r.T r.C ≤ LinearMap.ker (removed P).mkQ := by
  rw [Submodule.ker_mkQ]
  exact le_sup_left

noncomputable def R (s : o.Stable P) : Rest r →ₗ[F] Output P :=
  o.restMap (o.stableRep P s) (removed P).mkQ (removed_le P)

noncomputable def L (s : o.Stable P) : Output P :=
  (removed P).mkQ (o.displacement P s)

theorem canonical_rank [Fintype (o.Stable P)] :
    Nat.card (MulAction.fixedBy (Points r) P) =
      ∑ s, solutions (Module.finrank F (Output P)) (o.R P s) (o.L P s) := by
  exact o.fixed_projected P (onTop_exists P).choose_spec (o.stableRep P)
    (o.displacement P) (removed P).mkQ (o.R P) (o.stable_separated P)
    (o.stable_complete P) (o.displacement_spec P) (removed P).mkQ_surjective
    (Submodule.ker_mkQ _) (fun s => o.rest_image _ _ _)

theorem canonical_fubini :
    2^Module.finrank F (Rest r) * Nat.card (MulAction.fixedBy (Points r) P) =
      2^Module.finrank F (Output P) *
        Nat.card {w : o.Stable P × Rest r // o.R P w.1 w.2 = o.L P w.1} := by
  have : Finite (Rest r) := rest_finite r
  have : Module.Finite F (Rest r) := Module.Finite.of_finite
  have : Finite (o.Stable P) := o.stable_finite P
  let : Fintype (o.Stable P) := Fintype.ofFinite _
  rw [o.canonical_rank P]
  exact fubini (o.R P) (o.L P)

#print axioms canonical_rank
#print axioms canonical_fubini

end Gruppen2048.Binary.Fourth.Layer.Start
