module

public import Gruppen2048.FlatCentralizer
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Die effektive Bilddimension wird ohne Wahl einer Tabelle als
Kodimension des Zentralisatorraums gewonnen. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] [Finite G] {d n : ℕ}

theorem projection (U : Submodule F (Vec d)) :
    ∃ (j : ℕ) (r : Vec d →ₗ[F] Vec j) (l : Vec j →ₗ[F] Vec d),
      j ≤ d ∧ Function.RightInverse l r ∧ ∀ x y, r x = r y ↔ x+y ∈ U := by
  let j := Module.finrank F (Vec d ⧸ U)
  let e : (Vec d ⧸ U) ≃ₗ[F] Vec j :=
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun F).symm
  let r := e.toLinearMap.comp U.mkQ
  have hs : Function.Surjective r := e.surjective.comp U.mkQ_surjective
  obtain ⟨l,hl⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hj := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_fin_fun,Module.finrank_fin_fun] at hj
  refine ⟨j,r,l,hj,fun x => LinearMap.congr_fun hl x,fun x y => ?_⟩
  have hy : -y = y := neg_eq_of_add_eq_zero_right (Third.twice y)
  change e (U.mkQ x) = e (U.mkQ y) ↔ _
  rw [e.injective.eq_iff,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    sub_eq_add_neg,hy]

namespace Frame

variable (p : Frame G n) (c : Chart p.core d)

omit [Finite G] in
theorem B_zero {x : G} (hx : x ∈ series G 1) : p.toAxes.B x = 0 :=
  bit_zero.mpr (br_first (Binary.sq_mem p.z) hx)

theorem silent_B {x : G} (hx : x ∈ p.silent) : p.toAxes.B x = 0 := by
  obtain ⟨a,ha,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have hh : Commute (p.z^2) z :=
    Subgroup.mem_centralizer_iff.mp hz _ (p.core.pow_mem p.z_mem 2)
  rw [p.toAxes.B_mul,p.B_zero ha,Axes.B,hh.commutator_eq,bit_identity,zero_add]

theorem silent_C {x : G} (hx : x ∈ p.silent) : p.toAxes.C x = 0 := by
  obtain ⟨a,ha,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have hh : Commute p.t z :=
    Subgroup.mem_centralizer_iff.mp hz _ (p.core_le (series_antitone (by decide : 1 ≤ 2) p.ht))
  rw [p.toAxes.C_mul,Axes.C,bit_zero.mpr (br_first p.ht ha),Axes.C,hh.commutator_eq,bit_identity,zero_add]

theorem marked_B (hs : ∀ x, p.toAxes.A (c.s x) = 0) : ∃ x, p.toAxes.B (c.s x) = 1 := by
  obtain ⟨g,ha,hb⟩ := p.toAxes.independent
  obtain ⟨⟨a,x⟩,rfl⟩ := c.decode_bij.2 g
  change p.toAxes.A (a.val*c.s x) = 0 at ha
  change p.toAxes.B (a.val*c.s x) = 1 at hb
  rw [p.toAxes.A_mul,hs,add_zero] at ha
  rw [p.toAxes.B_mul,p.B_zero ((p.A_core a.property).mp ha),zero_add] at hb
  exact ⟨x,hb⟩

theorem rank (hs : ∀ x, p.toAxes.A (c.s x) = 0) :
    ∃ (j : ℕ) (r : Vec d →ₗ[F] Vec j) (l : Vec j →ₗ[F] Vec d),
      0 < j ∧ j ≤ d ∧ Function.RightInverse l r ∧
      (∀ x y, r x = r y ↔ ∃ a : p.core, a.val ∈ series G 1 ∧
        MulAut.conj a * c.action x = c.action y) ∧
      (∀ x y, r x = r y → p.toAxes.B (c.s x) = p.toAxes.B (c.s y) ∧
        p.toAxes.C (c.s x) = p.toAxes.C (c.s y)) := by
  obtain ⟨j,r,l,hj,hl,hr⟩ := projection (p.nullSpace c hs)
  refine ⟨j,r,l,?_,hj,hl,fun x y => (hr x y).trans (p.outer_iff c hs x y),?_⟩
  · obtain ⟨x,hb⟩ := p.marked_B c hs
    by_contra! h
    have hh : r x = r 0 := by
      funext i
      have := i.isLt
      omega
    have hx := (hr x 0).mp hh
    rw [add_zero] at hx
    exact one_ne_zero (hb.symm.trans (p.silent_B hx))
  · intro x y he
    have hx := (p.silent_add c hs x y).mp ((hr x y).mp he)
    have h₁ := p.silent_B hx
    have h₂ := p.silent_C hx
    rw [p.toAxes.B_mul] at h₁
    rw [p.toAxes.C_mul] at h₂
    exact ⟨add_right_cancel (h₁.trans (twice _).symm),add_right_cancel (h₂.trans (twice _).symm)⟩

end Frame
end Gruppen2048.Flat
