module

public import Gruppen2048.CubicRawRank

/-! Für Abbildungen mit beliebigem Kern sind statt einer Dimension
alle Bilddimensionen bis zur Dimension der Quelle zugelassen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

abbrev AtMost (f : V →ₗ[F] V) (k : ℕ) :=
  {E : Submodule F V // Stable f E ∧ Module.finrank F E ≤ k}

abbrev Intertwiners (f : V →ₗ[F] V) (k : ℕ) :=
  Σ A : First k, ↥(homs f A)

noncomputable def imageAt (f : V →ₗ[F] V) (k : ℕ) (u : Intertwiners f k) : AtMost f k :=
  ⟨LinearMap.range u.2.val, by
    rintro _ ⟨v,rfl⟩
    exact ⟨u.1 v,((mem_homs _ _ _).mp u.2.property v).symm⟩,
    (LinearMap.finrank_range_le _).trans (finrank_vec_frames k).le⟩

end Gruppen2048.Binary.Third.Interval
