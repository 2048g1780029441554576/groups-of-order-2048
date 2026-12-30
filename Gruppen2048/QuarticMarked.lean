module

public import Gruppen2048.QuarticLift
public import Gruppen2048.CubicYChange
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Quadratic shifts exhaust each mixed class. For a fixed identification of
the cubic quotient, the only ambiguity is the space of middle rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}
    {f : Layers.Model u → Layers.Model u → V 1} {g : Layers.Model v → Layers.Model v → V 1}
    {i : Layers.Model u ≃* Layers.Model v} {P : Vec d ≃ₗ[F] Vec d} {a : M → Vec 1}

def Marked (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (i : Layers.Model u ≃* Layers.Model v) : Prop :=
  ∃ j : Cover hf ≃* Cover hg, FactorModel.Induces (MulEquiv.refl _) i j

theorem marked_iff (hf : FactorModel.IsNormalizedCocycle f)
    (hg : FactorModel.IsNormalizedCocycle g) (i : Layers.Model u ≃* Layers.Model v) :
    Marked hf hg i ↔ Exact (difference f g i) :=
  (FactorModel.iso_inducing_iff hf hg (MulEquiv.refl _) i).trans
    (exact_difference (MulEquiv.refl _) i).symm

theorem last_trivial (U : V 1 ≃* V 1) : U = MulEquiv.refl _ := by
  apply MulEquiv.ext
  intro x
  by_cases hx : x = 1
  · exact hx ▸ map_one U
  have hn : x.toAdd ≠ 0 := hx
  rcases supportNonzero_vec_one x.toAdd (U x).toAdd hn with h0 | he
  · exact (hx (U.injective ((show U x = 1 from h0).trans (map_one U).symm))).elim
  · exact Multiplicative.toAdd.injective he

theorem iso_iff_marked [Finite M] [Finite N] (hu : Over u s) (hv : Over v s')
    (hB : Full L.square B) (hC : Full K.square C)
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (ht : FullTop f) (ht' : FullTop g) :
    Nonempty (Cover hf ≃* Cover hg) ↔ ∃ i, Marked hf hg i := by
  rw [extension_iso_iff_cochain (kernel_eq hf hu hB ht) (kernel_eq hg hv hC ht')]
  constructor
  · rintro ⟨U,i,hi⟩
    rw [last_trivial U] at hi
    exact ⟨i,(FactorModel.iso_inducing_iff hf hg _ i).mpr hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨MulEquiv.refl _,i,(FactorModel.iso_inducing_iff hf hg _ i).mp hi⟩

theorem shift_zero (f : Layers.Model u → Layers.Model u → V 1) : shift f 0 = f := by
  funext x y
  simp [shift,bil]

theorem marked_exists_iff (hi : ∀ x, (i x).val.1 = P x.val.1)
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (hu : Over u s) (hB : Full L.square B) :
    (∃ p, Marked (shift_law hf p) hg i) ↔ ∃ a, Mixed (difference f g i) a := by
  simp only [marked_iff]
  constructor
  · rintro ⟨p,hp⟩
    rw [← shift_zero g] at hp
    obtain ⟨a,ha,_⟩ := (exact_iff_mixed
      (difference_central (shift_law hf p) (shift_law hg 0) i)).mp hp
    exact ⟨a,(mixed_lift hi _ _).mp ha⟩
  · rintro ⟨a,ha⟩
    let p := errorColumns (difference f g i) a
    refine ⟨-p,?_⟩
    rw [← shift_zero g,fixed_lift_iff hi hf hg ha hu hB]
    change p + (-p - changeCoeffs P.symm 1 0) ∈ middleSpace s
    rw [map_zero,sub_zero,add_neg_cancel]
    exact Submodule.zero_mem _

theorem mixed_refl (f : Layers.Model u → Layers.Model u → V 1) :
    Mixed (difference f f (MulEquiv.refl _)) 0 := by
  constructor
  · rfl
  · intros; simp [residual,adjust,sectionChange,difference]
  · intros; simp [residual,adjust,sectionChange,difference]

theorem error_refl (hf : FactorModel.IsNormalizedCocycle f) :
    errorColumns (difference f f (MulEquiv.refl _)) 0 = 0 := by
  apply diag_injective
  funext x
  rw [(mixed_refl f).error_diag (difference_central hf hf _),diag_zero]
  simp [reduced,residual,adjust,sectionChange,difference]

abbrev MarkedSpace (s : Family d e) := Coeffs d ⧸ middleSpace s

theorem marked_shift_iff (hf : FactorModel.IsNormalizedCocycle f) (hu : Over u s)
    (hB : Full L.square B) (p q : Coeffs d) :
    Marked (shift_law hf p) (shift_law hf q) (MulEquiv.refl _) ↔
      (Submodule.Quotient.mk p : MarkedSpace s) = Submodule.Quotient.mk q := by
  rw [marked_iff,fixed_lift_iff (P := LinearEquiv.refl F _) (fun _ => rfl)
    hf hf (mixed_refl f) hu hB,error_refl hf,zero_add,Submodule.Quotient.eq]
  change p - changeColumns (LinearEquiv.refl F _) (LinearEquiv.refl F _) q ∈ middleSpace s ↔ _
  rw [changeColumns_refl]

end Gruppen2048.Binary.Fourth
