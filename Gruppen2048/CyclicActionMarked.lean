module

public import Gruppen2048.Marked

/-! Größen und erstes Glied der zentralen Gruppe zu einem markierten Datensatz. -/

@[expose] public section

namespace Gruppen2048.Binary.HasMarked

variable {D : Type} [Group D] {d h : ℕ} {p : Marked d} {t : D}
  {π : D →* Multiplicative (Vec d)} (hm : HasMarked p h t π)

include hm

/-- Wegen der nichtverschwindenden Linearform ist ein Quadrat ungerade
Potenz von t. Zusammen mit t² erzeugt es die ganze zyklische Untergruppe. -/
theorem series_eq : series D 1 = Subgroup.zpowers t := by
  apply le_antisymm
  · rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hm.squares x
    rw [hi]
    exact Subgroup.npow_mem_zpowers _ _
  · apply Subgroup.zpowers_le.mpr
    obtain ⟨v, hv⟩ : ∃ v, p.l v = 1 := by
      by_contra! hno
      apply p.ne
      apply LinearMap.ext
      intro v
      exact ((show ∀ x : F, x = 0 ∨ x = 1 by decide +kernel) _).resolve_right (hno v)
    obtain ⟨x, hx⟩ := hm.onto (Multiplicative.ofAdd v)
    obtain ⟨i, hi⟩ := hm.squares x
    have hu : x ^ 2 ∈ series D 1 := pow_mem_series x 1
    rw [hi, hx, show (Multiplicative.ofAdd v).toAdd = v from rfl, hv, show (1 : F).val = 1 from rfl, pow_succ,
      pow_mul] at hu
    exact ((series D 1).mul_mem_cancel_left
      ((series D 1).pow_mem (show t ^ 2 ∈ series D 1 from pow_mem_series t 1) i)).mp hu

theorem ker_eq_series : π.ker = series D 1 := hm.ker.trans hm.series_eq.symm

theorem series_order : Nat.card (series D 1) = 2 ^ h := by
  rw [hm.series_eq, Nat.card_zpowers, hm.order]

theorem series_cyclic : IsCyclic (series D 1) := by
  rw [hm.series_eq]
  exact Subgroup.isCyclic_zpowers _

theorem series_central : series D 1 ≤ Subgroup.center D := by
  rw [hm.series_eq]
  exact Subgroup.zpowers_le.mpr hm.central

theorem card : Nat.card D = 2 ^ (d + h) := by
  have he : π.ker.index = 2 ^ d := by
    change Nat.card (D ⧸ π.ker) = _
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hm.onto).toEquiv,
      Nat.card_congr (Multiplicative.toAdd (α := Vec d)), Nat.card_fun,
      Nat.card_zmod, Nat.card_fin]
  rw [← π.ker.card_mul_index, he, hm.ker_eq_series, hm.series_order, pow_add, mul_comm]

end Gruppen2048.Binary.HasMarked
