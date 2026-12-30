module

public import Gruppen2048.QuarticFlatIncFit

/-! Evaluate the unweighted row counts for the three allowed ambient subspaces. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} (c : Character P)

theorem cut_hits {U : Submodule F (Coeffs d)} (h : products c.val ≤ U) :
    cut P c.val U + weight P * 4 =
      nulls ((shift P).comp U.subtype) *
      hits (drift P) ((U.map (shift P)).comap (pureLinear c.val)) := by
  rw [cut_add c h,hits,← mul_tally]
  apply tally_congr
  intro K
  rw [fit_size c K,mul_left_comm]

theorem cut_top :
    cut P c.val ⊤ + weight P * 4 = topHits P c.val := by
  rw [cut_hits c le_top,topHits,nulls_res,meetSize,top_inf_eq,Submodule.map_top]
  rfl

theorem cut_inner :
    cut P c.val (space P c.val) + weight P * 4 = innerHits P c.val := cut_hits c le_sup_right

theorem cut_mid :
    cut P c.val (products c.val) = mid P * 4 := by
  have he : cut P c.val (products c.val) + weight P * 4 =
      nulls (drift P) * hits (drift P) (LinearMap.range (drift P)) := by
    rw [cut_add c le_rfl,hits,← mul_tally]
    apply tally_congr
    intro K
    rw [fit_prod c K,mul_left_comm]
  have hd := cut_dvd c le_rfl
  rw [mid,← he]
  omega

theorem room_even {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {U : Submodule F V} (h : U ≠ ⊤) : 2 ∣ room U := by
  have hlt : Module.finrank F U < Module.finrank F V := by
    have hh := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
    rwa [finrank_top] at hh
  exact dvd_pow_self 2 (by omega : Module.finrank F V - Module.finrank F U ≠ 0)

theorem large_twice :
    large P c.val * 8 = room (space P c.val) * (cut P c.val ⊤ + cut P c.val (space P c.val)) := by
  obtain ⟨a,ha⟩ := cut_dvd c le_top
  obtain ⟨b,hb⟩ := cut_dvd c (show products c.val ≤ space P c.val from le_sup_right)
  have he : 2 ∣ room (space P c.val) * (a+b) := by
    by_cases h : space P c.val = ⊤
    · rw [h] at hb
      exact dvd_mul_of_dvd_right (show 2 ∣ a+b by omega) _
    exact dvd_mul_of_dvd_left (room_even h) _
  have hx : (topHits P c.val + innerHits P c.val)/4 - 2*weight P = a + b := by
    rw [← cut_top c,← cut_inner c,ha,hb]
    omega
  rw [large,hx,ha,hb,← mul_add,mul_left_comm]
  omega

end Gruppen2048.Binary.Fourth.Flat.Incidence
