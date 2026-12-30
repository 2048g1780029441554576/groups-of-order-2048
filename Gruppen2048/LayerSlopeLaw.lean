module

public import Gruppen2048.LayerSlope

/-! Abziehen der Steigung beseitigt die Abhängigkeit des korrigierten
Restes vom Vertreter x. Insbesondere verschwindet auch der nichtlineare
Übertrag der gemeinsamen Hebung von g. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

private theorem combine_exact {G : Type} [Group G] {k : ℕ}
    {c f g : G → G → Vec k} (h : Exact c) (hf : Exact f) (hg : Exact g) :
    Exact (fun u v => c u v + f u v - g u v) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨b,hb⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨l+b-m,fun u v => ?_⟩
  have hh := congrArg₂ (· - ·) (congrArg₂ (· + ·) (hl u v) (hb u v)) (hm u v)
  rw [zero_add,sub_zero] at hh
  simp only [adjust,Pi.sub_apply,Pi.add_apply] at hh ⊢
  exact Eq.trans (by abel) hh

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (x y : Lower r)
    {a : Vec d →ₗ[F] Vec e} (z : Vec h →ₗ[F] Vec k)
    {w : Twist A.s → Vec h} {c f : Twist A.s → Twist A.s → Vec k}
    (hc : ∀ u v, carrierInc r.T (c u v) =
      Above.residue r.T (first A.s) r.C (o.cap x) (o.cap x) (midMove A.s a) w u v)
    (hf : ∀ u v, carrierInc r.T (f u v) =
      Above.residue r.T (first A.s) r.C (o.cap y) (o.cap y) (midMove A.s a) w u v)

include hc in
theorem slope_law (u v : Twist A.s) :
    carrierInc r.T (o.corrected x z c u v - changeTerm x a z u v) =
      Above.residue r.T (first A.s) r.C o.t o.t (midMove A.s a) w u v +
        carrierInc r.T (z ((parent A o.g).factor u v)) := by
  have he (t) : (midMove A.s a t).2 = t.2 := rfl
  rw [corrected,changeTerm,factor_shift]
  simp only [map_sub,map_add,hc,Above.residue,cap,vary,he,first]
  abel

include hc hf in
theorem transfer_slope (p : Pair d → Vec k)
    (hp : Exact (fun u v => o.corrected y z f u v - bil p u.2 v.2)) :
    Exact (fun u v => o.corrected x z c u v - bil (p + slope x a z - slope y a z) u.2 v.2) := by
  have he (u v) : o.corrected x z c u v - changeTerm x a z u v =
      o.corrected y z f u v - changeTerm y a z u v :=
    carrierInc_injective r.T ((o.slope_law x z hc u v).trans (o.slope_law y z hf u v).symm)
  have hh := combine_exact hp (slope_spec x a z).2 (slope_spec y a z).2
  have hbil (u v) : bil (p+slope x a z-slope y a z) u v =
      bil p u v + bil (slope x a z) u v - bil (slope y a z) u v := by
    simp only [bil,Pi.add_apply,Pi.sub_apply,smul_add,smul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  convert hh using 1
  funext u v
  rw [hbil,sub_eq_iff_eq_add.mp (he u v)]
  abel

#print axioms transfer_slope

end Gruppen2048.Binary.Fourth.Layer.Start
