module

public import Gruppen2048.QuarticFlatJointMass
public import Gruppen2048.QuarticFlatJointBlocks

/-! Stability is equivalent to compatible block actions on the rows, marks and quadratic refinement. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}
    {g : BasisChange d} {H : BasisChange r} {K : BasisChange k}
    {S : Vec r →ₗ[F] Vec k}

theorem Presents.stable (h : Presents p b U) :
    Hit g p.key ↔ Stable g b := by
  rw [hit_iff]
  constructor
  · rintro ⟨B,hB⟩
    let L := U.symm.trans (B.trans U)
    have hl (y) : (L (0,y)).1 = 0 :=
      (h.kernel _).mp (rad_map hB.square (h.adapted.rad y))
    obtain ⟨H,S,K,he⟩ := triangular L hl
    have hu (w) : U (B w) = (H (U w).1,S (U w).1 + K (U w).2) := by
      have hh := LinearEquiv.congr_fun he (U w)
      simpa only [L,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,triangle_eq] using hh
    have hr (v) := hu (quad a.S v)
    simp only [hB.preserves,h.rows] at hr
    refine ⟨fun x => by rw [← h.char,hB.char],H,S,K,fun v => congrArg Prod.fst (hr v),
      fun v => congrArg Prod.snd (hr v),⟨fun y => ?_,fun v hv y => ?_⟩,fun x => ?_⟩
    · have hh := hB.square (radIn U y)
      simpa only [h.square,hu,rad_eq,map_zero,zero_add,Base.Many.diag_zero] using hh
    · rw [← h.char] at hv
      have hh := hB.mark v hv _ (h.adapted.rad y)
      rw [h.mark _ ((hB.char _).trans hv) _ (rad_map hB.square (h.adapted.rad y)),
        h.mark _ hv _ (h.adapted.rad y),hu,rad_eq] at hh
      simpa only [map_zero,zero_add] using hh
    have hh := hB.square (topIn U x)
    simpa only [h.square,hu,top_eq,map_zero,add_zero,Prod.snd_zero] using hh
  rintro ⟨hc,H,S,K,ha,hq,⟨hs,hm⟩,hf⟩
  let B := U.trans ((triangle H S K).trans U.symm)
  have hu (w) : U (B w) = (H (U w).1,S (U w).1 + K (U w).2) := U.apply_symm_apply _
  refine ⟨B,fun x => by rw [h.char,hc],fun v => ?_,fun w => ?_,fun v hv w hw => ?_⟩
  · apply U.injective
    rw [hu,h.rows,h.rows,ha,hq]
  · rw [h.square,h.square,hu]
    simp only [map_add,Prod.snd_add,hs,← add_assoc]
    rw [hf _]
  have hw' : Base.Many.polar p.q (B w) = 0 := by
    rw [h.kernel,hu,(h.kernel _).mp hw]
    exact map_zero H
  have hv' : a.C (g v) = 0 := by rw [h.char,hc,← h.char,hv]
  rw [h.mark _ hv' _ hw',h.mark _ hv _ hw,hu,(h.kernel _).mp hw]
  simp only [map_zero,zero_add]
  exact hm v (h.char ▸ hv) _

theorem Bundle.hit (b : Bundle d r k) (hr : 0 < r) (he : e = r + k) :
    Hit g (b.key hr he) ↔ Stable g b :=
  (b.realize hr he).choose_spec.choose_spec.choose_spec.stable

end Gruppen2048.Binary.Fourth.Flat.Joint
