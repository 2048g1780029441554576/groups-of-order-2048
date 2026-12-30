module

public import Gruppen2048.LayerQuotient
public import Gruppen2048.LayerPeriods

/-! Der konstante Raum J ist genau der Beitrag der zentralen
Elternscherungen und der letzten Abschnittswechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {M : Type} [AddCommGroup M] {d e h k : ℕ}
    {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} {u : L.Law B t} {s : Family d e}
    {f : Layers.Model u → Layers.Model u → V k}
    {C : ActionData d h k} {T : Vec h →ₗ[F] Vec k}
    (hf : FactorModel.IsNormalizedCocycle f)
    (hC : ∀ (x : Layers.Model u) z, C x.val.1 z = (bracket f z x).toAdd)
    (hT : ∀ z, T z = (square f z).toAdd)
    (hu : Over u s) (hB : Full L.square B)

include hf hC hT hu hB in
theorem central_test (p : Pair d → Vec k) :
    (∃ l, Exact (fun x y => (f x y).toAdd - (f (shear u l x) (shear u l y)).toAdd -
      bil p x.val.1 y.val.1)) ↔ p ∈ J s 1 T C := by
  let i := MulEquiv.refl (Layers.Model u)
  let U := MulEquiv.refl (V k)
  have hi (x) : (i x).val.1 = (1 : First d) x.val.1 := rfl
  have he (x y) : gap f f i U x y = 0 := sub_self _
  have hr (x y) : residual (gap f f i U) 0 x y = 0 := by
    simp [residual,adjust,sectionChange,he]
  have hm : Mixed (gap f f i U) 0 := ⟨rfl,fun _ _ => hr _ _,fun _ _ => hr _ _⟩
  rw [mem_J]
  refine exists_congr fun l => ?_
  have hgap : (fun x y => (f x y).toAdd - (f (shear u l x) (shear u l y)).toAdd -
      bil p x.val.1 y.val.1) = gap (shift f 0) (shift f p) (i.trans (shear u l)) U := by
    funext x y
    change _ = (f x y).toAdd + bil 0 x.val.1 y.val.1 -
      ((f (shear u l x) (shear u l y)).toAdd + bil p (shear u l x).val.1 (shear u l y).val.1)
    rw [shear_first,shear_first,sub_sub,show bil (0 : Pair d → Vec k) x.val.1 y.val.1 = 0
      from by simp [bil],add_zero]
  have hm' := (mixed_altered hi hf hC 0 p l 0).mpr hm
  rw [hgap,← exact_adjust (correction (shift f p) i l)]
  change Exact (altered f f i U 0 p l) ↔ _
  rw [hm'.exact_iff (altered_central hf hf _ _ _) hu hB]
  refine exists_congr fun m => forall_congr' fun x => ?_
  rw [reduced,residual_altered hi hf hC,hr,zero_add,extra_diag hT,
    show changeColumns 1 (lin U) (0 : Pair d → Vec k) = 0 from top_one _,
    show changeColumns (1 : First d).symm 1 p = p from changeColumns_refl _,
    zero_sub,show -p = p from funext fun _ => neg_eq_of_add_eq_zero_left (twice _)]
  rfl

#print axioms central_test

end Gruppen2048.Binary.Fourth.Layer
