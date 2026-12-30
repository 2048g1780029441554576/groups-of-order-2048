module

public import Gruppen2048.LayerTop

/-! Quadratische Verschiebungen und eine zentrale Scherung gleichzeitig.
Die vor der Scherung zu lösenden gemischten Gleichungen bleiben gleich. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h k : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B B' : ActionData d e h}
    {t : Vec d → Vec d → M} {t' : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law B' t'}

def altered (f : Layers.Model u → Layers.Model u → V k)
    (g : Layers.Model v → Layers.Model v → V k) (i : Layers.Model u ≃* Layers.Model v)
    (U : V k ≃* V k) (p q : Pair d → Vec k) (l : Vec d →ₗ[F] Vec h) :=
  adjust (gap (shift f p) (shift g q) (i.trans (shear v l)) U) (correction (shift g q) i l)

def extra (g : Layers.Model v → Layers.Model v → V k)
    (U : V k ≃* V k) (P : First d) (C : ActionData d h k)
    (p q : Pair d → Vec k) (l : Vec d →ₗ[F] Vec h) (x y : Vec d) :=
  (lin U (bil p x y) - bil q (P x) (P y)) +
    (C (P x) (l (P y)) - (g (lastElt v (l (P x))) (lastElt v (l (P y)))).toAdd)

variable {f : Layers.Model u → Layers.Model u → V k}
    {g : Layers.Model v → Layers.Model v → V k} {i : Layers.Model u ≃* Layers.Model v}
    {U : V k ≃* V k} {P : First d} {C : ActionData d h k} {T : Vec h →ₗ[F] Vec k}
    (hi : ∀ x, (i x).val.1 = P x.val.1)
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (hC : ∀ (x : Layers.Model v) z, C x.val.1 z = (bracket g z x).toAdd)
    (hT : ∀ z, T z = (square g z).toAdd)
    (p q : Pair d → Vec k) (l : Vec d →ₗ[F] Vec h)

include hf hg in
theorem altered_central : Central (altered f g i U p q l) := by
  apply (Central.difference (shift_law hf p) (shift_law hg q) U (i.trans (shear v l))).adjusted
  simp [correction,(shift_law hg q).one_right]

include hi hg hC in
theorem altered_eq (x y : Layers.Model u) :
    altered f g i U p q l x y = gap f g i U x y + extra g U P C p q l x.val.1 y.val.1 := by
  have hb (z) (w : Layers.Model v) : bracket (shift g q) z w = bracket g z w := by
    simp [bracket,shift,lastElt,kernelElt,bil]
  have hz (z w) : shift g q (lastElt v z) (lastElt v w) = g (lastElt v z) (lastElt v w) := by
    simp [shift,lastElt,kernelElt,bil]
  rw [altered,gap_shear (shift_law hg q),hb,hz,← hC,hi,hi,extra,gap,gap,shift,shift,map_mul U,
    hi,hi]
  change ((U (f x y)).toAdd + lin U (bil p x.val.1 y.val.1) -
    ((g (i x) (i y)).toAdd + bil q (P x.val.1) (P y.val.1))) + _ = _
  abel

include hg in
theorem extra_zero (x : Vec d) :
    extra g U P C p q l 0 x = 0 ∧ extra g U P C p q l x 0 = 0 := by
  simp [extra,bil,lastElt,kernel_zero,hg.one_left,hg.one_right]

include hT in
theorem extra_diag (x : Vec d) :
    extra g U P C p q l x x =
      diag (changeColumns 1 (lin U) p - changeColumns P.symm 1 q) x +
      (T (l (P x)) + C (P x) (l (P x))) := by
  rw [extra,diag_sub,changeColumns_apply,changeColumns_apply,hT]
  change _ + (C (P x) (l (P x)) - (square g (l (P x))).toAdd) =
    (lin U (diag p x) - diag q (P x)) + _
  rw [sub_eq_add_neg (C _ _),neg_eq_of_add_eq_zero_left (twice _),add_comm (C _ _)]
  rfl

include hi hg hC in
theorem residual_altered (a : M → Vec k) (x y : Layers.Model u) :
    residual (altered f g i U p q l) a x y = residual (gap f g i U) a x y +
      extra g U P C p q l x.val.1 y.val.1 := by
  have he : sectionChange (altered f g i U p q l) a = sectionChange (gap f g i U) a := by
    funext w
    rw [sectionChange,sectionChange,altered_eq hi hg hC]
    change _ - (_ + extra g U P C p q l 0 _) = _
    rw [(extra_zero hg p q l _).1,add_zero]
  rw [residual,residual,adjust,adjust,he,altered_eq hi hg hC]
  abel

include hi hg hC in
theorem mixed_altered (a : M → Vec k) :
    Mixed (altered f g i U p q l) a ↔ Mixed (gap f g i U) a := by
  have hk (x y : M) : residual (altered f g i U p q l) a (kernelElt u x) (kernelElt u y) =
      residual (gap f g i U) a (kernelElt u x) (kernelElt u y) := by
    rw [residual_altered hi hg hC]
    exact (congrArg (_ + ·) (extra_zero hg p q l 0).1).trans (add_zero _)
  have ha (x : Vec d) (y : M) : residual (altered f g i U p q l) a (lift u x) (kernelElt u y) =
      residual (gap f g i U) a (lift u x) (kernelElt u y) := by
    rw [residual_altered hi hg hC]
    exact (congrArg (_ + ·) (extra_zero hg p q l x).2).trans (add_zero _)
  exact ⟨fun h => ⟨h.zero,fun x y => (hk x y).symm.trans (h.kernel x y),
    fun x y => (ha x y).symm.trans (h.action x y)⟩,
    fun h => ⟨h.zero,fun x y => (hk x y).trans (h.kernel x y),
    fun x y => (ha x y).trans (h.action x y)⟩⟩

end Gruppen2048.Binary.Fourth.Layer
