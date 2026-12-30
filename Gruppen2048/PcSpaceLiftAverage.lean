module

public import Gruppen2048.PcSpaceLiftCount
public import Gruppen2048.PcSpaceLiftEquiv
public import Gruppen2048.PcSpaceListRank

/-! Die Mittelung über die Basiswechsel der letzten Schicht kürzt sich heraus. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d k n : ℕ}

theorem freeInner_eq_lift (π : Vec d →ₗ[F] Vec k) (g : BasisChange d) (b : BasisChange k)
    (hp : ∀ x, π (g x) = b (π x)) :
    freeInner π.ker g k = liftTerm π g b * frames k k := by
  rw [← varyingLift_card, card_varyingLift π g b hp, basis_count, Nat.mul_comm]

theorem number_lift [Finite A] (ρ : A →* BasisChange d) (σ : A →* BasisChange k)
    (π : Vec d →ₗ[F] Vec k) (he : ∀ a x, π (ρ a x) = σ a (π x))
    (t : Fin n → A) (ht : Uniform t) :
    number ρ (freePredicate π.ker k) =
      (∑ i, liftTerm π (ρ (t i)) (σ (t i))) / n := by
  classical
  letI := Fintype.ofFinite A
  letI : Nonempty (Fin n) := ⟨ht.id.choose⟩
  have hp : Preserves ρ π.ker := by
    intro a x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, he, map_eq_zero_iff _ (σ a).injective]
  have hf : 0 < frames k k := by
    letI := finite_basis k
    rw [← basis_count]
    exact Nat.card_pos
  rw [free_by_family ρ hp t ht.perm k, Fintype.card_fin]
  have h (i : Fin n) := freeInner_eq_lift π (ρ (t i)) (σ (t i)) (he (t i))
  simp only [h, ← Finset.sum_mul]
  exact Nat.mul_div_mul_right _ _ hf

end Gruppen2048.Binary.Space
