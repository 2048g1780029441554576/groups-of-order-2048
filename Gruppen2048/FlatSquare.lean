module

public import Gruppen2048.FlatTower

/-! Die beiden nichttrivialen Koordinaten von Φ liefern
zwei Erzeuger von P₂, die wirklich miteinander vertauschen. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Chain PC

variable {G : Type} [Group G] {n : ℕ}

structure Frame (G : Type) [Group G] (n : ℕ) extends Tower G n where
  w : G
  hw : w ∈ series G 1
  aw : toAxes.a w = 0
  bw : toAxes.b w = 1

variable [Finite G]

theorem Tower.frame (p : Tower G n) : Nonempty (Frame G n) := by
  obtain ⟨w,hw,ha,hb⟩ := p.toAxes.second
  exact ⟨p,w,hw,ha,hb⟩

namespace Frame

variable (p : Frame G n)

def r := ⁅p.w,p.z⁆
def c := ⁅p.w,p.r⁆

omit [Finite G] in
theorem hr : p.r ∈ series G 2 := br_mem p.hw p.z

omit [Finite G] in
theorem nr : p.r ∉ series G 3 := bit_one.mp p.bw

theorem hs : p.w^2 ∈ series G 3 := p.s.first p.l₂ p.l₃ _ p.hw

theorem ns : p.w^2 ∉ series G 4 := by
  apply bit_one.mp
  rw [p.toAxes.square p.hw,p.aw,p.bw,mul_zero,zero_add]

theorem nv : p.r^2 ∉ series G 5 :=
  mt (p.s.square_iff p.l₂ le_rfl p.l₂ p.l₄ p.hr).mp p.nr

omit [Finite G] in
theorem hc : p.c ∈ series G 4 := by
  rw [c,← inv_mem_iff,commutatorElement_inv]
  exact br_first p.hr p.hw

omit [Finite G] in
private theorem sq_pair {K : Type} [Group K] {x y : K}
    (hx : Commute ⁅x,y⁆ x) (h : ⁅x,y⁆^2 = 1) : Commute (x^2) y := by
  rw [← commutatorElement_eq_one_iff_commute,sq_br,hx.commutator_eq,h,inv_one,one_mul]

omit [Finite G] in
private theorem fixed {K : Type} [Group K] (x z : K) (y : K) (he : y = ⁅x,z⁆)
    (hy : Commute ⁅y,z⁆ x) (hh : Commute ⁅y,z⁆ y)
    (hc : Commute ⁅x,y⁆ y) : Commute ⁅x,y⁆ z := by
  let f := MulAut.conj z
  have hx : f x = y⁻¹*x := by
    rw [he,MulAut.conj_apply,commutatorElement_def]
    group
  have h : f y = ⁅y,z⁆⁻¹*y := by
    rw [MulAut.conj_apply,commutatorElement_def]
    group
  have hf : f ⁅x,y⁆ = ⁅x,y⁆ := by
    rw [map_commutatorElement,hx,h,commutatorElement_mul_right_eq_mul_conj]
    have h₁ := ((hh.symm.inv_left.mul_left hy.symm).inv_right).commutator_eq
    rw [h₁,one_mul,commutatorElement_mul_left_eq_conj_mul,
      (Commute.refl y).inv_left.commutator_eq,mul_one]
    rw [hc.symm.inv_left.eq,mul_inv_cancel_right]
    have h₂ : Commute ⁅y,z⁆ ⁅x,y⁆ := by
      rw [commutatorElement_def x y]
      exact ((hy.mul_right hh).mul_right hy.inv_right).mul_right hh.inv_right
    rw [h₂.inv_left.eq,mul_inv_cancel_right]
  rw [MulAut.conj_apply] at hf
  exact (show Commute z ⁅x,y⁆ from (mul_inv_eq_iff_eq_mul.mp hf)).symm

theorem deep : p.c ∈ series G (n-1) := by
  apply p.toTower.terminal (by decide : 2 ≤ 4) p.hc
  intro j hj hjc
  let π := QuotientGroup.mk' (series G (j+2))
  have hsq : π p.c ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (p.s.later (by omega : 2 ≤ j) _ hjc)
  have hc : ∀ x ∈ series G 1, Commute (π p.c) (π x) := by
    intro x hx
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (br_first hjc hx)
  have hw := hc p.w p.hw
  have hr := hc p.r (series_antitone (by decide : 1 ≤ 2) p.hr)
  rw [c,map_commutatorElement] at hsq hw hr
  have hwr := sq_pair hw hsq
  have hrw : Commute ((π p.r)^2) (π p.w) := by
    apply sq_pair
    · rw [← commutatorElement_inv]; exact hr.inv_left
    · rw [← commutatorElement_inv,inv_pow,hsq,inv_one]
  have hw' := p.toTower.commute_span π (π p.w) (by decide : 2 ≤ 3) p.hs p.ns
    (p.s _ p.hr) p.nv (by rw [map_pow]; exact (Commute.refl _).pow_left 2)
    (by rw [map_pow]; exact hrw)
  have hr' := p.toTower.commute_span π (π p.r) (by decide : 2 ≤ 3) p.hs p.ns
    (p.s _ p.hr) p.nv (by rw [map_pow]; exact hwr)
    (by rw [map_pow]; exact (Commute.refl _).pow_left 2)
  have hd := br_mem p.hr p.z
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅p.c,p.z⁆ = 1
  rw [map_commutatorElement,c,map_commutatorElement]
  exact (fixed _ _ _ (by rw [r,map_commutatorElement])
    (by rw [← map_commutatorElement]; exact hw' _ hd)
    (by rw [← map_commutatorElement]; exact hr' _ hd) hr).commutator_eq

end Frame
end Gruppen2048.Flat
