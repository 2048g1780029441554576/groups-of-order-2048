module

public import Gruppen2048.QuarticFlatEquivariance
public import Gruppen2048.ChainFix

/-! The fixed-point contribution of a nonempty fixed fibre is the linear quotient weight. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} (b : Pattern a) (g : BasisChange d)

abbrev Fixed := {u : b.Fibre // g • u.val = u.val}

noncomputable def weight : ℕ :=
  2 ^ Module.finrank F (Coeffs d ⧸ (b.space ⊔ LinearMap.range (changeCoeffs g 1 - LinearMap.id)))

theorem fixed_card (he : e = 3) (hu : Nonempty (b.Fixed g)) :
    Nat.card (b.Fixed g) = b.weight g := by
  obtain ⟨⟨⟨u,j,hj,rfl⟩,hg⟩⟩ := hu
  let hs := space_stable hj hg he
  rw [weight,← Chain.quotient_fixed _ _ hs]
  apply Nat.card_congr
  symm
  apply Equiv.subtypeEquiv (parametrize he hj)
  intro x
  obtain ⟨q,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change b.space.mkQ (changeCoeffs g 1 q) = b.space.mkQ q ↔ g • (point hj q).val = (point hj q).val
  rw [point_map hj hg,← Subtype.ext_iff,point_eq he hj]
  exact Submodule.Quotient.eq _

theorem fixed_cases (he : e = 3) :
    Nat.card (b.Fixed g) = 0 ∨ Nat.card (b.Fixed g) = b.weight g := by
  by_cases h : Nonempty (b.Fixed g)
  · exact Or.inr (b.fixed_card g he h)
  let : IsEmpty (b.Fixed g) := not_nonempty_iff.mp h
  exact Or.inl (by simp)

theorem weight_moved (hs : b.row ∈ b.moves) :
    b.weight g = 2 ^ Module.finrank F
      (Coeffs d ⧸ (b.moves ⊔ LinearMap.range (changeCoeffs g 1 - LinearMap.id))) := by
  have hh : Submodule.span F {b.row} ≤ b.moves := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs)
  rw [weight,space,sup_eq_left.mpr hh]

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
