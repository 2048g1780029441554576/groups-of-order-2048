module

public import Gruppen2048.LayerRestAffine

/-! Bei affinen unteren Vertretern und affiner rechter Seite genügt
nach dem Tausch für jede Restscherung eine einzige Rangrechnung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

attribute [local instance] lowerGroup restGroup

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)
    {I Y : Type} [AddCommGroup I] [Module F I] [Module.Finite F I] [Fintype I]
    [AddCommGroup Y] [Module F Y] [Module.Finite F Y]
    (x : Lower r) (v : I →ₗ[F] Lower r) (π : (Pair d → Vec k) →ₗ[F] Y)
    (hj : J A.s 1 r.T r.C ≤ LinearMap.ker π)
    (b : Y) (f : I →ₗ[F] Y)

omit [Fintype I] [Module.Finite F I] [Module.Finite F Y] in
theorem swap_test (t : Rest r) (s : I) :
    o.restMap (x+v s) π hj t = b + f s ↔
      (π.comp ((slopeMap t).comp v) - f) s = b - o.restMap x π hj t := by
  rw [o.rest_affine (x+v s),o.rest_affine x,slope_add,map_add,← add_assoc]
  change _ + π (slope (v s) t.val.1 t.val.2.2) = _ ↔
    π (slope (v s) t.val.1 t.val.2.2) - f s = _
  rw [sub_eq_sub_iff_add_eq_add,add_comm (π _)]

theorem swapped [Fintype (Rest r)] :
    2^Module.finrank F (Rest r) *
        (∑ s, solutions (Module.finrank F Y) (o.restMap (x+v s) π hj) (b + f s)) =
      2^Module.finrank F Y *
        (∑ t : Rest r, solutions (Module.finrank F I)
          (π.comp ((slopeMap t).comp v) - f) (b - o.restMap x π hj t)) := by
  have : Module.Finite F (Rest r) := Module.Finite.of_finite
  rw [fubini_swapped (fun s => o.restMap (x+v s) π hj) (fun s => b + f s)]
  apply congrArg (2^Module.finrank F Y * ·)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [linear_solutions]
  exact Nat.card_congr (Equiv.subtypeEquivRight (o.swap_test x v π hj b f t))

theorem fixed_swap [Fintype (Rest r)] {U : V k ≃* V k}
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U)
    (l : I → Pair d → Vec k)
    (hi : Function.Injective (fun s => o.indexOf (x + v s)))
    (hs : ∀ z : Points r, P • z = z → ∃ s, z ∈ o.cell (x + v s))
    (hl : ∀ s, P • o.classOf (x+v s,0) = o.classOf (x+v s,l s))
    (hp : Function.Surjective π)
    (hk : LinearMap.ker π = J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop P.val U))
    (hb : ∀ s, π (l s) = b + f s) :
    2^Module.finrank F (Rest r) * Nat.card (MulAction.fixedBy (Points r) P) =
      2^Module.finrank F Y *
        (∑ t : Rest r, solutions (Module.finrank F I)
          (π.comp ((slopeMap t).comp v) - f) (b - o.restMap x π hj t)) := by
  rw [o.fixed_projected P ht (fun s => x + v s) l π
    (fun s => o.restMap (x+v s) π hj) hi hs hl hp hk (fun s => o.rest_image _ _ _)]
  simp only [hb]
  exact o.swapped x v π hj b f

#print axioms fixed_swap

end Gruppen2048.Binary.Fourth.Layer.Start
