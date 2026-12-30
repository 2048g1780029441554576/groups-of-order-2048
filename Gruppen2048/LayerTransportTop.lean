module

public import Gruppen2048.LayerResidual

/-! Eliminierung aller letzten Koketten sowie aller zentralen Scherungen
mit einer einzigen Unterraumprüfung. Der affine Offset bleibt erhalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h k : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B B' : ActionData d e h}
    {t : Vec d → Vec d → M} {t' : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law B' t'} {s : Family d e}
    {f : Layers.Model u → Layers.Model u → V k}
    {g : Layers.Model v → Layers.Model v → V k} {i : Layers.Model u ≃* Layers.Model v}
    {U : V k ≃* V k} {P : First d} {C : ActionData d h k} {T : Vec h →ₗ[F] Vec k}
    (hi : ∀ x, (i x).val.1 = P x.val.1)
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (hC : ∀ (x : Layers.Model v) z, C x.val.1 z = (bracket g z x).toAdd)
    (hT : ∀ z, T z = (square g z).toAdd)
    (hu : Over u s) (hB : Full L.square B)
    (p q : Pair d → Vec k)

include hi hf hg hC hT hu hB in
theorem transport_top :
    (∃ l, Exact (gap (shift f p) (shift g q) (i.trans (shear v l)) U)) ↔
      ∃ a : M → Vec k, Mixed (gap f g i U) a ∧
        errorColumns (gap f g i U) a +
          (changeColumns 1 (lin U) p - changeColumns P.symm 1 q) ∈ J s P T C := by
  have he (l) : Exact (gap (shift f p) (shift g q) (i.trans (shear v l)) U) ↔
      Exact (altered f g i U p q l) := (exact_adjust (correction (shift g q) i l)).symm
  have test (l) {a} (hm : Mixed (gap f g i U) a) :
      Exact (altered f g i U p q l) ↔ ∃ m : Vec e →ₗ[F] Vec k, ∀ x,
        diag (errorColumns (gap f g i U) a +
          (changeColumns 1 (lin U) p - changeColumns P.symm 1 q)) x +
          (T (l (P x)) + C (P x) (l (P x))) = m (quad s x) := by
    have hm' := (mixed_altered hi hg hC p q l a).mpr hm
    rw [hm'.exact_iff (altered_central hf hg _ _ _) hu hB]
    refine exists_congr fun m => forall_congr' fun x => ?_
    have hc : Central (gap f g i U) := Central.difference hf hg U i
    rw [diag_add,hm.error_diag hc,reduced,reduced,residual_altered hi hg hC,
      extra_diag hT,add_assoc]
    rfl
  constructor
  · rintro ⟨l,hl⟩
    have h := (he l).mp hl
    obtain ⟨a,ha,_⟩ := (exact_iff_mixed (altered_central hf hg _ _ _)).mp h
    have hm := (mixed_altered hi hg hC p q l a).mp ha
    exact ⟨a,hm,(mem_J _ _ _ _ _).mpr ⟨l,(test l hm).mp h⟩⟩
  · rintro ⟨a,hm,hq⟩
    obtain ⟨l,hl⟩ := (mem_J _ _ _ _ _).mp hq
    exact ⟨l,(he l).mpr ((test l hm).mpr hl)⟩

theorem step_top (p q : Fourth.Label d e h k) (P : First d) (x y : Pair d → Vec k) :
    (∃ (i : Parent p ≃* Parent q) (U : V k ≃* V k),
        (∀ w, (i w).val.1 = P w.val.1) ∧ Exact (gap (shift p.2.val x) (shift q.2.val y) i U)) ↔
      ∃ (i : Parent p ≃* Parent q) (U : V k ≃* V k) (a : Third.Carrier p.1.1.S → Vec k),
        (∀ w, (i w).val.1 = P w.val.1) ∧ Mixed (gap p.2.val q.2.val i U) a ∧
        errorColumns (gap p.2.val q.2.val i U) a +
          (changeColumns 1 (lin U) x - changeColumns P.symm 1 y) ∈
            J p.1.1.s P (read q).T (read q).C := by
  have key (i : Parent p ≃* Parent q) (U : V k ≃* V k) (hi : ∀ w, (i w).val.1 = P w.val.1) :=
    transport_top (U := U) hi p.2.property.1 q.2.property.1
      (read_spec q).2.1 (read_spec q).1 (p.1.1.over p.1.2) p.1.1.full x y
  constructor
  · rintro ⟨i,U,hi,hg0⟩
    have hz : i.trans (shear (q.1.1.law q.1.2) 0) = i := by
      apply MulEquiv.ext
      intro w
      change lastElt _ ((0 : Vec d →ₗ[F] Vec h) _) * i w = i w
      simp [lastElt,kernel_zero]
    obtain ⟨a,ha,hm⟩ := (key i U hi).mp ⟨0,by rw [hz]; exact hg0⟩
    exact ⟨i,U,a,hi,ha,hm⟩
  · rintro ⟨i,U,a,hi,ha,hm⟩
    obtain ⟨l,hl⟩ := (key i U hi).mpr ⟨a,ha,hm⟩
    exact ⟨i.trans (shear (q.1.1.law q.1.2) l),U,fun w =>
      (shear_first (q.1.1.law q.1.2) l (i w)).trans (hi w),hl⟩

#print axioms transport_top
#print axioms step_top

end Gruppen2048.Binary.Fourth.Layer
