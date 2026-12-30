module

public import Gruppen2048.QuarticFlatJointAction
public import Gruppen2048.CubicWideThreeMove

/-! The ordinary transpose of a dual action represents the inverse action. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {k : ℕ} {K : BasisChange k} {as : List ℕ}

theorem dual_dual (K : BasisChange k) : Code.dual (Code.dual K) = K := by
  apply LinearEquiv.ext
  intro x
  apply (dualVec k).injective
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := (Code.dual K).surjective y
  rw [dual_value,LinearEquiv.symm_apply_apply,dual_swap (K x),dual_value,
    LinearEquiv.symm_apply_apply,dual_swap v]

theorem dual_inv (K : BasisChange k) : Code.dual K⁻¹ = (Code.dual K)⁻¹ :=
  map_inv (Code.contra k) K

theorem encodes_dual (ha : DualColumns K as) : Encodes (Code.dual K) as := by
  have he := dual_cols ha
  exact ⟨he.len,he.bound,he.unit_eq⟩

theorem transpose_inv (ha : Encodes (Code.dual K) as) :
    Encodes K⁻¹ (Wide.transpose k as) := by
  have he := encodes_dual (Wide.transpose_dual ha)
  rwa [dual_inv,dual_dual] at he

theorem dual_act {c : ℕ} {l : Covec k} (ha : DualColumns K as)
    (hc : unpack k c = Code.coordinates k l) :
    unpack k (applyBits as c) = Code.coordinates k (pullForm K l) := by
  rw [(encodes_dual ha).apply,hc,Code.dual_apply]

end Gruppen2048.Binary.Fourth.Flat.Joint
