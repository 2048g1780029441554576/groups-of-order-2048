module

public import Gruppen2048.QuarticFlatJointChoose

/-! The radical marks can be extended with freely chosen values transverse to the character kernel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

variable {X : Floor d r}

abbrev topIn (U : Coordinates e r k) :=
  U.symm.toLinearMap.comp (LinearMap.inl F (Vec r) (Vec k))

abbrev radIn (U : Coordinates e r k) :=
  U.symm.toLinearMap.comp (LinearMap.inr F (Vec r) (Vec k))

theorem top_eq (U : Coordinates e r k) (v) : U (topIn U v) = (v,0) :=
  U.apply_symm_apply _

theorem rad_eq (U : Coordinates e r k) (v) : U (radIn U v) = (0,v) :=
  U.apply_symm_apply _

theorem split_eq (U : Coordinates e r k) (w) :
    topIn U (U w).1 + radIn U (U w).2 = w := by
  apply U.injective
  rw [map_add,top_eq,rad_eq]
  simp

theorem Adapted.rad (h : Adapted p X U) (v) :
    Base.Many.polar p.q (radIn U v) = 0 := by
  rw [h.kernel,rad_eq]

theorem Adapted.recover (h : Adapted p X U) {w} (hw : Base.Many.polar p.q w = 0) :
    radIn U (U w).2 = w := by
  have he := split_eq U w
  rwa [(h.kernel _).mp hw,map_zero,zero_add] at he

theorem Adapted.derive (h : Adapted p X U) (v : Vec d) (hv : a.C v = 1) (l : Covec k) :
    ∃ M : Marks d k, (∀ z, (M z).1 v = l z) ∧
      (∀ x, a.C x = 0 → ∀ w, Base.Many.polar p.q w = 0 → p.n x w = (M (U w).2).1 x) ∧
      ∀ w, Base.Many.polar p.q w = 0 → bit p.q w = (M (U w).2).2 := by
  let m := p.n.flip.comp (radIn U)
  let c := (l - (p.n v).comp (radIn U)).smulRight a.C
  refine ⟨(m+c).prod ((bit p.q).comp (radIn U)),fun z => ?_,fun x hx w hw => ?_,fun w hw => ?_⟩
  · change p.n v (radIn U z) + (l z - p.n v (radIn U z)) * a.C v = l z
    rw [hv,mul_one,add_sub_cancel]
  · change _ = p.n x (radIn U (U w).2) + _ * a.C x
    rw [hx,mul_zero,add_zero,h.recover hw]
  change _ = bit p.q (radIn U (U w).2)
  rw [h.recover hw]

theorem Adapted.refinement (h : Adapted p X U) {M : Marks d k}
    (hs : ∀ w, Base.Many.polar p.q w = 0 → bit p.q w = (M (U w).2).2) :
    ∃ q, (∀ w, Scalar.value p.q w = Scalar.value q (U w).1 + (M (U w).2).2) ∧
      Function.Injective (Base.Many.polar q) := by
  let f := fun x y => Scalar.form p.q (topIn U x) (topIn U y)
  have hf : Normal f := normal_bil
    (fun x y z => by simp only [f,map_add,Scalar.left])
    (fun x y z => by simp only [f,map_add,Scalar.right])
  obtain ⟨q,hq⟩ := Scalar.represent hf
  have he (w) : Scalar.value p.q w = Scalar.value q (U w).1 + (M (U w).2).2 := by
    have hh := Base.Many.diag_add p.q (topIn U (U w).1) (radIn U (U w).2)
    have hu := h.rad (U w).2
    rw [split_eq,Base.Many.polar_symm,h.rad,LinearMap.zero_apply,add_zero,
      ← bit_rad _ hu,hs _ hu,rad_eq] at hh
    rw [← hq]
    exact hh
  refine ⟨q,he,?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  have hh : Base.Many.polar p.q (topIn U z) = 0 := by
    apply LinearMap.ext
    intro w
    rw [polar_split he,top_eq]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hz) _
  rw [h.kernel,top_eq] at hh
  exact hh

end Gruppen2048.Binary.Fourth.Flat.Joint
