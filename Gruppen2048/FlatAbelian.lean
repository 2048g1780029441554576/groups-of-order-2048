module

public import Gruppen2048.FlatSquare

/-! Die Drehung durch z² kehrt den abelschen Schwanz ab P₃ um. -/

@[expose] public section

namespace Gruppen2048.Flat.Frame

open scoped commutatorElement
open Chain PC

variable {G : Type} [Group G] [Finite G] {n : ℕ} (p : Frame G n) {x y : G}

include p

omit [Finite G] in
theorem top_comm (hx : x ∈ series G (n-1)) (y : G) : Commute x y := by
  have hh := br_mem hx y
  have := p.long
  rw [p.toTower.done (by omega),Subgroup.mem_bot] at hh
  exact commutatorElement_eq_one_iff_commute.mp hh

omit [Finite G] in
theorem top_sq (hx : x ∈ series G (n-1)) : x ^ 2 = 1 := by
  have hh := sq_mem hx
  have := p.long
  rw [p.toTower.done (by omega),Subgroup.mem_bot] at hh
  exact hh

theorem pair : Commute (p.w^2) p.r := by
  rw [← commutatorElement_eq_one_iff_commute,sq_br]
  exact (by rw [(p.top_comm p.deep p.w).commutator_eq,p.top_sq p.deep,inv_one,one_mul] :
    ⁅p.c,p.w⁆⁻¹ * p.c ^ 2 = 1)


theorem abelian (hx : x ∈ series G 2) (hy : y ∈ series G 2) : Commute x y := by
  have ha (a : G) (ha : Commute p.r a) (hb : Commute (p.w^2) a) :
      ∀ x ∈ series G 2, Commute x a :=
    p.toTower.commute_span (MonoidHom.id G) a le_rfl p.hr p.nr p.hs p.ns ha hb
  exact ha y (ha _ (Commute.refl _) p.pair y hy).symm
    (ha _ p.pair.symm (Commute.refl _) y hy).symm x hx

theorem fourth : p.z^4 ∈ series G (n-1) := by
  have h := p.s.first p.l₂ p.l₃ _ (show p.z^2 ∈ series G 1 from pow_mem_series p.z 1)
  rw [← pow_mul] at h
  apply p.toTower.terminal (by decide : 2 ≤ 3) h
  intro i _ _
  rw [((Commute.refl p.z).pow_left 4).commutator_eq]
  exact one_mem _

theorem flip_br (x : G) :
    p.z^2 * ⁅x,p.z^2⁆ * (p.z^2)⁻¹ = ⁅x,p.z^2⁆⁻¹ := by
  let d := p.z^2
  have hd : d^2 * x = x*d^2 := by
    rw [show d^2 = p.z^4 by rw [show d = p.z^2 from rfl,← pow_mul]]
    exact (p.top_comm p.fourth x).eq
  change d * ⁅x,d⁆ * d⁻¹ = ⁅x,d⁆⁻¹
  rw [commutatorElement_def]
  calc d * (x*d*x⁻¹*d⁻¹) * d⁻¹ = d*x*d⁻¹ * (d^2 * x⁻¹) * (d^2)⁻¹ := by group
       _ = (x*d*x⁻¹*d⁻¹)⁻¹ := by rw [(show Commute (d^2) x from hd).inv_right.eq]; group

def inverted (p : Frame G n) : Subgroup G where
  carrier := {x | x ∈ series G 2 ∧ p.z^2 * x * (p.z^2)⁻¹ = x⁻¹}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨mul_mem hx.1 hy.1,?_⟩
    rw [mul_inv_rev,← (p.abelian hx.1 hy.1).inv_left.inv_right.eq,← hx.2,← hy.2]
    group
  inv_mem' := by
    intro x hx
    refine ⟨inv_mem hx.1,?_⟩
    simpa [mul_assoc] using congrArg Inv.inv hx.2

theorem invert (hx : x ∈ series G 3) : p.z^2 * x * (p.z^2)⁻¹ = x⁻¹ := by
  have hz : p.z^2 ∈ series G 1 := pow_mem_series p.z 1
  have h₃ := br_first p.hw hz
  have h₄ := br_first p.hr hz
  have e₃ : ⁅p.w,p.z^2⁆ ∉ series G 4 := by
    apply bit_one.mp
    rw [p.toAxes.pair_sq p.hw,p.toAxes.C_z,mul_one]
    exact p.bw
  have e₄ : ⁅p.r,p.z^2⁆ ∉ series G 5 := by
    apply bit_one.mp
    rw [p.l₄.right_sq (p.s.next (by decide)) (br_mem p.hr p.z)]
    have := p.long
    exact bit_one.mpr (p.toTower.shift (by decide : 2 ≤ 3) (by omega) (br_mem p.hr _)
      (p.toTower.shift le_rfl (by omega) p.hr p.nr))
  have hs := p.toTower.span (by decide : 2 ≤ 3) p.inverted h₃ e₃ h₄ e₄
    ⟨series_antitone (by decide : 2 ≤ 3) h₃,p.flip_br _⟩
    ⟨series_antitone (by decide : 2 ≤ 4) h₄,p.flip_br _⟩
  exact (hs hx).2

end Gruppen2048.Flat.Frame
