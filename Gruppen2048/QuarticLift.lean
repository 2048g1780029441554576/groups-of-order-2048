module

public import Gruppen2048.QuarticMiddle
public import Gruppen2048.CubicChangeForm
public import Gruppen2048.CubicTensorDefs

/-! Quadratic shifts of the last layer, and the precise effect of a fixed
isomorphism of the two cubic quotients on those shifts. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h k : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s : Family d e}

def shift (f : Layers.Model u → Layers.Model u → V k) (p : Pair d → Vec k)
    (x y : Layers.Model u) : V k :=
  f x y * Multiplicative.ofAdd (bil p x.val.1 y.val.1)

theorem shift_law {f : Layers.Model u → Layers.Model u → V k}
    (hf : FactorModel.IsNormalizedCocycle f) (p : Pair d → Vec k) :
    FactorModel.IsNormalizedCocycle (shift f p) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x y z => ?_⟩
  · simp [shift,hf.one_left,bil]
  · simp [shift,hf.one_right,bil]
  · unfold shift
    rw [mul_mul_mul_comm,mul_mul_mul_comm (f y z),hf.assoc]
    congr 1
    apply Multiplicative.toAdd.injective
    change bil p x.val.1 y.val.1 + bil p (x.val.1 + y.val.1) z.val.1 =
      bil p y.val.1 z.val.1 + bil p x.val.1 (y.val.1 + z.val.1)
    simp only [bil,Pi.add_apply,add_mul,mul_add,add_smul,Finset.sum_add_distrib]
    abel

theorem shift_full (f : Layers.Model u → Layers.Model u → V k) (p : Pair d → Vec k) :
    FullTop (shift f p) ↔ FullTop f := by
  have he (z : Vec h) : square (shift f p) z = square f z := by
    simp [square,shift,lastElt,kernelElt,bil]
  have hb (z : Vec h) (x : Layers.Model u) : bracket (shift f p) z x = bracket f z x := by
    simp [bracket,shift,lastElt,kernelElt,bil]
  simp only [FullTop,values,funext he,hb]

variable {f : Layers.Model u → Layers.Model u → V 1} {g : Layers.Model v → Layers.Model v → V 1}

def difference (f : Layers.Model u → Layers.Model u → V 1)
    (g : Layers.Model v → Layers.Model v → V 1) (i : Layers.Model u ≃* Layers.Model v)
    (x y : Layers.Model u) : Vec 1 :=
  (f x y).toAdd - (g (i x) (i y)).toAdd

theorem difference_central (hf : FactorModel.IsNormalizedCocycle f)
    (hg : FactorModel.IsNormalizedCocycle g) (i : Layers.Model u ≃* Layers.Model v) :
    Central (difference f g i) :=
  Central.difference hf hg (MulEquiv.refl _) i

variable {i : Layers.Model u ≃* Layers.Model v} {P : Vec d ≃ₗ[F] Vec d} {a : M → Vec 1}
    (hi : ∀ x, (i x).val.1 = P x.val.1)

include hi in
theorem difference_shift (p q : Coeffs d) (x y : Layers.Model u) :
    difference (shift f p) (shift g q) i x y =
      difference f g i x y + (bil p x.val.1 y.val.1 - bil q (P x.val.1) (P y.val.1)) := by
  unfold difference shift
  rw [hi,hi]
  exact add_sub_add_comm _ _ _ _

include hi in
theorem residual_lift (p q : Coeffs d) (x y : Layers.Model u) :
    residual (difference (shift f p) (shift g q) i) a x y =
      residual (difference f g i) a x y +
        (bil p x.val.1 y.val.1 - bil q (P x.val.1) (P y.val.1)) := by
  have he : sectionChange (difference (shift f p) (shift g q) i) a =
      sectionChange (difference f g i) a := by
    funext z
    rw [sectionChange,sectionChange,difference_shift hi]
    simp [kernelElt,bil]
  rw [residual,residual,adjust,adjust,he,difference_shift hi]
  abel

include hi in
theorem mixed_lift (p q : Coeffs d) :
    Mixed (difference (shift f p) (shift g q) i) a ↔ Mixed (difference f g i) a := by
  have hm (x y : M) : residual (difference (shift f p) (shift g q) i) a
      (kernelElt u x) (kernelElt u y) = residual (difference f g i) a (kernelElt u x)
        (kernelElt u y) := by rw [residual_lift hi]; simp [kernelElt,bil]
  have hv (x : Vec d) (y : M) : residual (difference (shift f p) (shift g q) i) a
      (lift u x) (kernelElt u y) = residual (difference f g i) a (lift u x) (kernelElt u y) := by
    rw [residual_lift hi]; simp [kernelElt,bil]
  exact ⟨fun h => ⟨h.zero,fun x y => (hm x y).symm.trans (h.kernel x y),
      fun x y => (hv x y).symm.trans (h.action x y)⟩,
    fun h => ⟨h.zero,fun x y => (hm x y).trans (h.kernel x y),
      fun x y => (hv x y).trans (h.action x y)⟩⟩

include hi in
theorem error_lift (hf : FactorModel.IsNormalizedCocycle f)
    (hg : FactorModel.IsNormalizedCocycle g) (hm : Mixed (difference f g i) a)
    (p q : Coeffs d) :
    errorColumns (difference (shift f p) (shift g q) i) a =
      errorColumns (difference f g i) a + (p - changeColumns P.symm 1 q) := by
  apply diag_injective
  funext x
  have hm' := (mixed_lift hi p q).mpr hm
  rw [hm'.error_diag (difference_central (shift_law hf _) (shift_law hg _) _),
    diag_add,hm.error_diag (difference_central hf hg _),diag_sub,changeColumns_apply,
    reduced,reduced,residual_lift hi]
  rfl

include hi in
theorem fixed_lift_iff (hf : FactorModel.IsNormalizedCocycle f)
    (hg : FactorModel.IsNormalizedCocycle g) (hm : Mixed (difference f g i) a)
    (hu : Over u s) (hB : Full L.square B) (p q : Coeffs d) :
    Exact (difference (shift f p) (shift g q) i) ↔
      errorColumns (difference f g i) a + (p - changeColumns P.symm 1 q) ∈ middleSpace s := by
  rw [((mixed_lift hi p q).mpr hm).exact_iff_mem
    (difference_central (shift_law hf _) (shift_law hg _) _) hu hB,error_lift hi hf hg hm]

end Gruppen2048.Binary.Fourth
