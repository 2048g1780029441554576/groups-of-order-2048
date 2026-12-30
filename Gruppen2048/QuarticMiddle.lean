module

public import Gruppen2048.QuarticDiagonal
public import Gruppen2048.CubicRowSpace

/-! Any two solutions of the mixed equations differ by a linear map
from the second layer. Thus the remaining diagonal is defined modulo
the rows of the original quadratic map. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {M : Type} [AddCommGroup M] {d e h k : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {u : L.Law B t}
    {s : Family d e} {c : Layers.Model u → Layers.Model u → Vec k} {a b : M → Vec k}

theorem residual_sub (c : Layers.Model u → Layers.Model u → Vec k) (b a : M → Vec k)
    (x y : Layers.Model u) :
    residual c b x y - residual c a x y =
      (b-a) (x*y).val.2 - (b-a) x.val.2 - (b-a) y.val.2 := by
  simp only [residual,adjust,sectionChange,Pi.sub_apply]
  abel

theorem Mixed.difference (ha : Mixed c a) (hb : Mixed c b) (hB : Full L.square B) :
    ∃ U : Vec e →ₗ[F] Vec k, ∀ m, (b-a) m = U (L.proj m) := by
  have hadd (m n : M) : (b-a) (m+n) = (b-a) m + (b-a) n := by
    have hh := residual_sub c b a (kernelElt u m) (kernelElt u n)
    rw [hb.kernel,ha.kernel,sub_self,← kernel_add] at hh
    exact sub_eq_zero.mp ((sub_sub _ _ _).symm.trans hh.symm)
  let δ : M →+ Vec k := {
    toFun := b-a
    map_zero' := by rw [Pi.sub_apply,ha.zero,hb.zero,sub_self]
    map_add' := hadd }
  have hz (z : Vec h) : δ (L.inc z) = 0 := by
    have hle : AddSubgroup.closure (Set.range L.square ∪ {z | ∃ v w, B v w = z}) ≤
        (δ.comp L.inc).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ (⟨w,rfl⟩ | ⟨v,w,rfl⟩)
      · obtain ⟨m,rfl⟩ := L.surj w
        change δ (L.inc (L.square (L.proj m))) = 0
        rw [L.dbl,map_add,twice]
      · obtain ⟨m,rfl⟩ := L.surj w
        have hh := residual_sub c b a (lift u v) (kernelElt u m)
        rw [hb.action,ha.action,sub_self] at hh
        change 0 = δ (0 + m + L.inc (B v (L.proj m)) + t v 0) - δ 0 - δ m at hh
        rw [u.right,add_zero,zero_add,map_zero,sub_zero,map_add,add_sub_cancel_left] at hh
        exact hh.symm
    rw [show AddSubgroup.closure (Set.range L.square ∪ {z | ∃ v w, B v w = z}) = ⊤
      from hB] at hle
    exact hle (AddSubgroup.mem_top z)
  have he (m n : M) (h : L.proj m = L.proj n) : δ m = δ n := by
    obtain ⟨z,hh⟩ := (L.exact (m-n)).mp (by rw [map_sub,h,sub_self])
    exact sub_eq_zero.mp ((map_sub δ m n).symm.trans (hh ▸ hz z))
  choose j hj using L.surj
  obtain ⟨U,hU⟩ := linear_of_additive (fun w => δ (j w)) (by
    intro x y
    rw [← map_add]
    apply he
    rw [map_add,hj,hj,hj])
  exact ⟨U,fun m => (he m (j (L.proj m)) (hj _).symm).trans (hU _).symm⟩

theorem residual_shift (hu : Over u s) (U : Vec e →ₗ[F] Vec k)
    (h : ∀ m, (b-a) m = U (L.proj m)) (x y : Layers.Model u) :
    residual c b x y - residual c a x y = U (cross s x.val.1 y.val.1) := by
  rw [residual_sub,h,h,h,val_mul,extension]
  simp only [map_add,L.proj_inc,hu _ _,map_zero]
  abel

theorem Mixed.shift (ha : Mixed c a) (hu : Over u s) (U : Vec e →ₗ[F] Vec k)
    (h : ∀ m, (b-a) m = U (L.proj m)) : Mixed c b := by
  constructor
  · have hh := h 0
    rwa [Pi.sub_apply,ha.zero,sub_zero,map_zero,map_zero] at hh
  · intro m n
    have hh := residual_shift (c := c) hu U h (kernelElt u m) (kernelElt u n)
    rw [ha.kernel,sub_zero] at hh
    exact hh.trans (by simp [kernelElt,cross])
  · intro v m
    have hh := residual_shift (c := c) hu U h (lift u v) (kernelElt u m)
    rw [ha.action,sub_zero] at hh
    exact hh.trans (by simp [lift,kernelElt,cross])

theorem Mixed.exact_iff (ha : Mixed c a) (hc : Central c) (hu : Over u s)
    (hB : Full L.square B) :
    Exact c ↔ ∃ U : Vec e →ₗ[F] Vec k, ∀ v, reduced c a v v = U (quad s v) := by
  rw [exact_iff_mixed hc]
  constructor
  · rintro ⟨b,hb,hz⟩
    obtain ⟨U,hU⟩ := hb.difference ha hB
    refine ⟨U,fun v => ?_⟩
    have he : reduced c a v v - reduced c b v v = U (quad s v) :=
      residual_shift (c := c) hu U hU (lift u v) (lift u v)
    rwa [hz,sub_zero] at he
  · rintro ⟨U,hU⟩
    let b (m : M) := a m + U (L.proj m)
    have h (m : M) : (b-a) m = U (L.proj m) := add_sub_cancel_left _ _
    refine ⟨b,ha.shift hu U h,fun v => ?_⟩
    have he : reduced c b v v - reduced c a v v = U (quad s v) :=
      residual_shift (c := c) hu U h (lift u v) (lift u v)
    rw [sub_eq_iff_eq_add,hU,twice] at he
    exact he

theorem Mixed.exact_iff_mem {c : Layers.Model u → Layers.Model u → Vec 1} {a : M → Vec 1}
    (ha : Mixed c a) (hc : Central c) (hu : Over u s) (hB : Full L.square B) :
    Exact c ↔ errorColumns c a ∈ middleSpace s := by
  rw [ha.exact_iff hc hu hB]
  constructor
  · rintro ⟨U,hU⟩
    refine ⟨U,diag_injective (funext fun x => ?_)⟩
    rw [middle_diag,ha.error_diag hc,hU]
  · rintro ⟨U,hU⟩
    refine ⟨U,fun x => ?_⟩
    rw [← ha.error_diag hc,← hU,middle_diag]

end Gruppen2048.Binary.Fourth
