module

public import Gruppen2048.FlatDihedral

/-! Der normale Kern N über der Geraden zΦ. Bei e=2 ist sein Zentrum
genau der letzte Term der Reihe, insbesondere zentral in der ganzen Gruppe. -/

@[expose] public section

namespace Gruppen2048.Flat.Frame

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] {n : ℕ} (p : Frame G n) {x : G}

noncomputable section

def π : G →* G ⧸ series G 1 := QuotientGroup.mk' _

theorem π_one : π x = 1 ↔ x ∈ series G 1 := QuotientGroup.eq_one_iff _

theorem π_sq (x : G) : π x * π x = 1 := by
  rw [← sq,← map_pow,π_one]
  exact pow_mem_series x 1

def core : Subgroup G where
  carrier := {x | π x = 1 ∨ π x = π p.z}
  one_mem' := Or.inl (map_one _)
  mul_mem' := by
    intro x y hx hy
    change π (x*y) = 1 ∨ π (x*y) = π p.z
    rw [map_mul]
    rcases hx with h|h <;> rcases hy with k|k <;> simp [h,k,π_sq]
  inv_mem' := by
    intro x hx
    have hh : π x⁻¹ = π x := by rw [map_inv,inv_eq_of_mul_eq_one_right (π_sq x)]
    change π x⁻¹ = 1 ∨ π x⁻¹ = π p.z
    rw [hh]
    exact hx

theorem core_le : series G 1 ≤ p.core := fun _ h => Or.inl (π_one.mpr h)

theorem z_mem : p.z ∈ p.core := Or.inr rfl

instance normal : p.core.Normal where
  conj_mem x hx g := by
    have hc : ⁅g,x⁆ ∈ series G 1 :=
      br_mem (i := 0) (by rw [series_zero]; exact Subgroup.mem_top _) _
    rw [show g*x*g⁻¹ = ⁅g,x⁆*x by simp [commutatorElement_def,mul_assoc]]
    exact p.core.mul_mem (p.core_le hc) hx

theorem cosets (hx : x ∈ p.core) : x * p.z ∈ series G 1 ∨ x ∈ series G 1 := by
  rcases hx with h|h
  · exact Or.inr (π_one.mp h)
  · left
    rw [← π_one,map_mul,h,π_sq]

theorem outside : p.z ∉ series G 1 := fun h =>
  p.nr (br_first p.hw h)

theorem size_core : Nat.card p.core = 2 * Nat.card (series G 1) := by
  have h : (series G 1).relIndex p.core = 2 :=
    Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
      ⟨p.z,p.z_mem,p.outside,fun _ => p.cosets⟩
  rw [← Subgroup.relIndex_mul_card (series G 1) p.core,h,inf_eq_left.mpr p.core_le]

variable [Finite G]

theorem plane_zero (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hx : x ∈ series G 1) (ha : p.toAxes.a x = 0) (hb : p.toAxes.b x = 0) :
    x ∈ series G 2 := by
  change (⟨x,hx⟩ : series G 1) ∈ (series G 2).subgroupOf (series G 1)
  rw [← p.toAxes.plane_ker he]
  change Multiplicative.ofAdd (p.toAxes.a x,p.toAxes.b x) = 1
  rw [ha,hb]
  rfl

theorem central_iff (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hx : x ∈ p.core) : (∀ y ∈ p.core, Commute x y) ↔ x ∈ series G (n-1) := by
  refine ⟨fun h => ?_,fun h y _ => p.top_comm h y⟩
  have hw := h p.w (p.core_le p.hw)
  have hz := h p.z p.z_mem
  have h₁ : x ∈ series G 1 := by
    rcases p.cosets hx with h|h
    · have h' := br_first p.hw h
      rw [commutatorElement_mul_right_eq_mul_conj,hw.symm.commutator_eq,one_mul] at h'
      exact (p.nr ((bit_zero.mp ((bit_conj x ⁅p.w,p.z⁆).symm.trans (bit_zero.mpr h'))))).elim
    · exact h
  have ha := p.toAxes.pair h₁ p.hw
  rw [hw.commutator_eq,bit_identity,p.bw,p.aw,mul_one,mul_zero,add_zero] at ha
  have hb : p.toAxes.b x = 0 := by rw [Axes.b,hz.commutator_eq,bit_identity]
  apply p.toTower.terminal le_rfl (p.plane_zero he h₁ ha.symm hb)
  intro j _ _
  rw [hz.commutator_eq]
  exact one_mem _

include p in
omit [Finite G] in
theorem top_card : Nat.card (series G (n-1)) = 2 := by
  have := p.long
  have hh := p.line (n-1) (by omega) (by omega)
  rw [Line,p.toTower.done (by omega : n ≤ n-1+1),Subgroup.card_bot,one_mul] at hh
  exact hh

end
end Gruppen2048.Flat.Frame
