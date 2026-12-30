module

public import Gruppen2048.QuarticFlatIncNumbers

/-! Weighted intersections of invariant planes with an arbitrary subspace. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {D : V →ₗ[F] V} {x y : V}

noncomputable def hits (D : V →ₗ[F] V) (U : Submodule F V) :=
  tally fun J : Plane D => degree J * meetSize U J.val

theorem hits_eq (D : V →ₗ[F] V) (U : Submodule F V) :
    hits D U = tally (degree (D := D)) + marked D id U := by
  unfold hits marked
  rw [← tally_add]
  apply tally_congr
  intro J
  have hp : 0 < meetSize U J.val := Nat.card_pos
  rw [mul_comm,← Nat.sub_add_cancel (show 1 ≤ meetSize U J.val from hp),add_mul,one_mul,id_eq]
  rw [Nat.add_sub_cancel,add_comm]

theorem meet_le (U : Submodule F V) (D : V →ₗ[F] V) :
    meetSize U (LinearMap.ker D) ≤ meetSize U (LinearMap.ker (square D)) := by
  have h : U ⊓ LinearMap.ker D ≤ U ⊓ LinearMap.ker (square D) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    change D (D x) = 0
    rw [LinearMap.mem_ker.mp hx.2,map_zero]
  exact Nat.card_le_card_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem plane_meet (r : Regular D) (U : Submodule F V) :
    hits D U = tally (degree (D := D)) +
      2 * (meetSize U (LinearMap.ker D) - 1) * (nulls D - 2) +
      (meetSize U (root D)-1) * nulls D +
      2 * (meetSize U (LinearMap.ker (square D)) - meetSize U (LinearMap.ker D)) +
      (meetSize U (LinearMap.ker (cycle D))-1) := by
  rw [hits_eq]
  have h := double_count r id U
  simp only [id_eq,← nulls.eq_def] at h
  have hp : 0 < meetSize U (LinearMap.ker D) := Nat.card_pos
  have := meet_le U D
  ring_nf at h ⊢
  omega

theorem root_meet (D : V →ₗ[F] V) (U : Submodule F V) :
    meetSize (U.comap D) (LinearMap.ker (square D)) = meetSize U (root D) * nulls D := by
  have he : meetSize (U.comap D) (LinearMap.ker (square D)) =
      Nat.card {x : V // D x ∈ U ⊓ LinearMap.ker D} := rfl
  rw [he,preimage_rank,← nulls_eq,meetSize,root,inf_assoc]

end Gruppen2048.Binary.Fourth.Flat.Incidence
