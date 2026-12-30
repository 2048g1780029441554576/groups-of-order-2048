module

public import Gruppen2048.QuarticFlatOrigin

/-! A translation in the middle space removes the change of the radical functional. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {g : BasisChange d}
    {B : BasisChange e} {L : Covec e} {R : b.Root g L}

theorem Origin.translate (o : Origin R) (he : e = 3) (s : b.Stable g B) (hl : L b.r = 1)
    (hi : b.c b.r b.r = 1 → ∀ w, L (B w) = L w) :
    ∃ z, ∀ w (i : F), b.c (B w + i • z) (B w + i • z) + i * L (B w + i • z) =
      b.c w w + i * L w := by
  rcases scalar_cases (b.c b.r b.r) with hs|hs
  · let D := alternating o.good.1
    let deltaForm := L + L.comp B.symm.toLinearMap
    have hr : B.symm b.r = b.r := B.symm_apply_eq.mpr s.axis.symm
    have hh : deltaForm ∈ LinearMap.range D := by
      apply (dual_mem_range_iff D _).mpr
      intro r h
      have hk : D r = 0 := LinearMap.ext fun v => (pair_swap r v).trans (h v)
      have hd := o.good.single.radical r o.good.single.middle_killed he o.good.strong
      rcases hd.mp hk with h0|h0
      · rw [h0,map_zero]
      change r = b.r at h0
      simp only [deltaForm,h0,LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
        hr,tensor_add_self]
    obtain ⟨v,hv⟩ := hh
    let z := v + (b.c v v + L v) • b.r
    have hz : D z = deltaForm := by
      have h0 : D b.r = 0 := LinearMap.ext o.good.single.middle_killed
      dsimp only [z]; rw [map_add,map_smul,h0,smul_zero,add_zero,hv]
    have hq : b.c z z = L z := by
      dsimp only [z]
      rw [shift_square,hs,mul_zero,add_zero,map_add,map_smul,hl,smul_eq_mul,mul_one,
        add_comm (L v),add_assoc,tensor_add_self,add_zero]
    refine ⟨z,fun w i => ?_⟩
    rcases scalar_cases i with rfl|rfl
    · rw [zero_smul,add_zero,s.square]
      simp
    have hu := pair_middleSquare o.good.1 (B w) z
    rw [o.good.2.1,o.good.2.1,o.good.2.1,pair_swap,
      show a.pair o.j z (B w) = deltaForm (B w) from LinearMap.congr_fun hz _,s.square,hq] at hu
    simp only [deltaForm,LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at hu
    rw [one_smul,one_mul,one_mul,hu,map_add L (B w) z]
    linear_combination tensor_add_self (L z) + tensor_add_self (L (B w))
  exact ⟨0,fun w i => by rw [smul_zero,add_zero,s.square,hi hs]⟩

theorem Origin.squares (o : Origin R) (he : e = 3) (s : b.Stable g B) (hl : L b.r = 1)
    (hi : b.c b.r b.r = 1 → ∀ w, L (B w) = L w) :
    ∃ z, ∀ x : a.Q, a.c x = 0 → ∀ y : a.Q, y.2 = g x.2 →
      o.W y = B (o.W x) + b.n x.2 • z + R.t x.2 • b.r → o.j y y = o.j x x := by
  obtain ⟨z,hz⟩ := o.translate he s hl hi
  refine ⟨z,fun x hx y hy hw => ?_⟩
  have hc : a.c y = 0 := by rw [Base.c,hy,s.char]; exact hx
  rw [o.square y hc,o.square x hx,hw,hy,s.mark _ hx,shift_square,map_add,map_smul,
    smul_eq_mul,hl,mul_one,← hz (o.W x) (b.n x.2)]
  have hh := R.comp.2.1 x.2 hx
  linear_combination hh

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
