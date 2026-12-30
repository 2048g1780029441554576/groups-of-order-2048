module

public import Gruppen2048.QuarticInflate

/-! Elimination of all central shears of a given cubic isomorphism by
one subspace membership test. The affine constant is retained. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B B' : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law B' r} {s : Family d e}
    {f : Layers.Model u → Layers.Model u → V 1} {g : Layers.Model v → Layers.Model v → V 1}
    {i : Layers.Model u ≃* Layers.Model v} {P : Vec d ≃ₗ[F] Vec d} {a : M → Vec 1}
    {T : Vec h →ₗ[F] Vec 1} {C : ActionData d h 1}

def shearDefect (g : Layers.Model v → Layers.Model v → V 1)
    (P : Vec d ≃ₗ[F] Vec d) (C : ActionData d h 1) (l : Vec d →ₗ[F] Vec h) : Cochain d 1 :=
  fun x y => C (P x) (l (P y)) - (g (lastElt v (l (P x))) (lastElt v (l (P y)))).toAdd

theorem shear_inflates (hi : ∀ x, (i x).val.1 = P x.val.1)
    (f : Layers.Model u → Layers.Model u → V 1) (hg : FactorModel.IsNormalizedCocycle g)
    (hC : ∀ (x : Layers.Model v) z, C x.val.1 z = (bracket g z x).toAdd)
    (l : Vec d →ₗ[F] Vec h) :
    Inflates (difference f g i)
      (adjust (difference f g (i.trans (shear v l))) (transfer g i l)) (shearDefect g P C l) := by
  constructor
  · intro x
    simp [shearDefect,lastElt,kernel_zero,hg.one_left]
  · intro x
    simp [shearDefect,lastElt,kernel_zero,hg.one_right]
  · intro x y
    rw [difference_shear f hg,← hC,hi,hi]
    rfl

theorem defect_diag (P : Vec d ≃ₗ[F] Vec d) (C : ActionData d h 1)
    (hT : ∀ z, T z = (square g z).toAdd) (l : Vec d →ₗ[F] Vec h) (x : Vec d) :
    diag (changeCoeffs P.symm 1 (shearMap T C l)) x = shearDefect g P C l x x := by
  change diag (changeColumns P.symm 1 (shearMap T C l)) x = _
  rw [changeColumns_apply,scalarEquiv_triv,shearMap_diag,hT]
  change (square g (l (P x))).toAdd + C (P x) (l (P x)) =
    C (P x) (l (P x)) - (square g (l (P x))).toAdd
  rw [add_comm,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]

theorem marked_shear_iff (hi : ∀ x, (i x).val.1 = P x.val.1)
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (hm : Mixed (difference f g i) a) (hu : Over u s) (hB : Full L.square B)
    (hT : ∀ z, T z = (square g z).toAdd)
    (hC : ∀ (x : Layers.Model v) z, C x.val.1 z = (bracket g z x).toAdd)
    (l : Vec d →ₗ[F] Vec h) :
    Marked hf hg (i.trans (shear v l)) ↔
      errorColumns (difference f g i) a + changeCoeffs P.symm 1 (shearMap T C l) ∈ middleSpace s := by
  have hw := shear_inflates hi f hg hC l
  have hc := (difference_central hf hg (i.trans (shear v l))).adjusted
    (b := transfer g i l) (by simp [transfer,hg.one_right])
  rw [marked_iff,← exact_adjust (transfer g i l),(hw.mixed hm).exact_iff_mem hc hu hB,
    hw.error hm (difference_central hf hg i) hc (defect_diag P C hT l)]

def transportSpace (s : Family d e) (P : Vec d ≃ₗ[F] Vec d) (T : Vec h →ₗ[F] Vec 1)
    (C : ActionData d h 1) : Submodule F (Coeffs d) :=
  middleSpace s ⊔ LinearMap.range ((changeCoeffs P.symm 1).comp (shearMap T C))

theorem mem_transportSpace (s : Family d e) (P : Vec d ≃ₗ[F] Vec d)
    (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1) (w : Coeffs d) :
    w ∈ transportSpace s P T C ↔
      ∃ l, w + changeCoeffs P.symm 1 (shearMap T C l) ∈ middleSpace s := by
  rw [transportSpace,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,_,⟨l,rfl⟩,rfl⟩
    refine ⟨-l,?_⟩
    rwa [LinearMap.comp_apply,map_neg,map_neg,add_neg_cancel_right]
  · rintro ⟨l,hl⟩
    refine ⟨_,hl,_,LinearMap.mem_range_self _ (-l),?_⟩
    rw [LinearMap.comp_apply,map_neg,map_neg,add_neg_cancel_right]

theorem transport_iff (hi : ∀ x, (i x).val.1 = P x.val.1)
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (hm : Mixed (difference f g i) a) (hu : Over u s) (hB : Full L.square B)
    (hT : ∀ z, T z = (square g z).toAdd)
    (hC : ∀ (x : Layers.Model v) z, C x.val.1 z = (bracket g z x).toAdd)
    (p q : Coeffs d) :
    (∃ l, Marked (shift_law hf p) (shift_law hg q) (i.trans (shear v l))) ↔
      errorColumns (difference f g i) a + (p - changeCoeffs P.symm 1 q) ∈ transportSpace s P T C := by
  have ht (z) : T z = (square (shift g q) z).toAdd := by
    simp [hT,square,shift,lastElt,kernelElt,bil]
  have hc (x : Layers.Model v) (z) : C x.val.1 z = (bracket (shift g q) z x).toAdd := by
    rw [hC]
    simp [bracket,shift,lastElt,kernelElt,bil]
  rw [mem_transportSpace]
  refine exists_congr fun l => ?_
  rw [marked_shear_iff hi _ _ ((mixed_lift hi _ _).mpr hm) hu hB ht hc,
    error_lift hi hf hg hm]
  rfl

end Gruppen2048.Binary.Fourth
