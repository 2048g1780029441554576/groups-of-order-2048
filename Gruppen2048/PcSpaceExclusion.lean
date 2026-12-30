module

public import Gruppen2048.PcSpaceBadSplit
public import Gruppen2048.PcSpacePoint
public import Gruppen2048.PcSpacePointSum
public import Gruppen2048.PcSpaceDescent

/-! Die ausgeschlossenen Richtungen werden bahnenweise abgezogen.
Ein echter nichttrivialer Schnitt hat genau einen markierten Punkt. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d : ℕ} {ρ : A →* BasisChange d} {K : Plane d}

noncomputable def pointTerm (ρ : A →* BasisChange d) (K : Plane d) (k : ℕ) (f : Vec d) :=
  number (onPoint ρ f) (fun U => rankOf U = k ∧ f ∈ U) -
    number (onPoint ρ f) (fun U => rankOf U = k ∧ K ≤ U)

theorem exclusion (hp : Preserves ρ K) (hu : UniqueIntersection K) (hne : K ≠ ⊥) (k : ℕ)
    (xs : List (Vec d)) (hx : ∀ f ∈ xs, f ∈ K ∧ f ≠ 0)
    (hc : ∀ v ∈ K, v ≠ 0 → ∃ f ∈ xs, ∃ a : A, ρ a f = v)
    (hn : xs.Pairwise (fun f g => ∀ a : A, ρ a f ≠ g)) :
    number ρ (fun U => rankOf U = k ∧ Disjoint K U) =
      number ρ (fun U => rankOf U = k) -
        number ρ (fun U => rankOf U = k ∧ K ≤ U) - (xs.map (pointTerm ρ K k)).sum := by
  have he : xs.map (fun f => number ρ (fun U => properRank k K U ∧ meets ρ f U)) =
      xs.map (pointTerm ρ K k) := by
    refine List.map_congr_left (fun f hf => ?_)
    exact (number_point ρ hp hu (hx f hf).1 (hx f hf).2 k).trans (hp.point_difference (hx f hf).1 k)
  rw [hp.split_rank k hx hc hne, number_meets ρ hp hu k xs hx hn, he,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

theorem exact_rank (ρ : A →* BasisChange d) (k : ℕ) :
    number ρ (fun U => rankOf U = k+1) = allOrbits ρ (k+1) - allOrbits ρ k := by
  rw [orbits_step, Nat.add_sub_cancel_left]

theorem containing_rank {e : ℕ} (ρ : A →* BasisChange d) (σ : A →* BasisChange e)
    (π : Vec d →ₗ[F] Vec e) (hs : Function.Surjective π)
    (he : ∀ a v, π (ρ a v) = σ a (π v)) (k : ℕ) :
    number ρ (fun U => rankOf U = k+1 + rankOf π.ker ∧ π.ker ≤ U) =
      allOrbits σ (k+1) - allOrbits σ k := by
  rw [containing_kernel ρ σ π hs he, exact_rank]

end Gruppen2048.Binary.Space
