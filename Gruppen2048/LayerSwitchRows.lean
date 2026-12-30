module

public import Gruppen2048.LayerSwitchPrefix

/-! Die inaktiven Zeilen werden in die Fixpunktgleichung aufgenommen.
Eine stabile Ergänzung liefert zu jeder Basis genau eine Matrix R.
Die Summe über R und die Zeilen kostet also den Faktor |GL(V)|. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch.Rows
open scoped Classical

variable (V W : Type) [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

abbrev Family := {f : V →ₗ[F] W // Function.Injective f}
abbrev Space := ↥(Set.range (fun f : Family V W => LinearMap.range f.val))

variable {V W}

def spanOf (f : Family V W) : Space V W := ⟨LinearMap.range f.val, f, rfl⟩
def change (f : Family V W) (R : V ≃ₗ[F] V) : Family V W :=
  ⟨f.val.comp R.toLinearMap,f.property.comp R.injective⟩
def act (P : W ≃ₗ[F] W) (f : Family V W) : Family V W :=
  ⟨P.toLinearMap.comp f.val,P.injective.comp f.property⟩

theorem span_change (f : Family V W) (R : V ≃ₗ[F] V) : spanOf (change f R) = spanOf f := by
  apply Subtype.ext
  change LinearMap.range (f.val.comp R.toLinearMap) = _
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (show Function.Surjective R.toLinearMap from R.surjective),
    Submodule.map_top]
  rfl

theorem change_inj (f : Family V W) : Function.Injective (change f) := by
  intro R S h
  exact LinearEquiv.ext fun x => f.property (LinearMap.congr_fun (congrArg Subtype.val h) x)

theorem change_onto (f g : Family V W) (h : spanOf g = spanOf f) :
    ∃ R, change f R = g := by
  let a := LinearEquiv.ofInjective g.val g.property
  let b := LinearEquiv.ofInjective f.val f.property
  let c := LinearEquiv.ofEq _ _ (show LinearMap.range g.val = LinearMap.range f.val from
    congrArg Subtype.val h)
  refine ⟨(a.trans c).trans b.symm,Subtype.ext (LinearMap.ext fun x => ?_)⟩
  exact congrArg Subtype.val (b.apply_symm_apply (c (a x)))

theorem fibre_size (U : Space V W) :
    Nat.card {f : Family V W // spanOf f = U} = Nat.card (V ≃ₗ[F] V) := by
  obtain ⟨_,f,rfl⟩ := U
  let e : (V ≃ₗ[F] V) → {g : Family V W // spanOf g = spanOf f} :=
    fun R => ⟨change f R,span_change f R⟩
  apply Eq.symm
  apply Nat.card_congr
  refine Equiv.ofBijective e ⟨fun _ _ h => change_inj f (congrArg Subtype.val h),?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨R,hR⟩ := change_onto f g hg
  exact ⟨R,Subtype.ext hR⟩

variable [Fintype (V ≃ₗ[F] V)]

theorem stable_row (P : W ≃ₗ[F] W) (f : Family V W) (n : ℕ) :
    (if (spanOf f).val.map P.toLinearMap = (spanOf f).val then n else 0) =
      ∑ R : V ≃ₗ[F] V, if change f R = act P f then n else 0 := by
  have he : (spanOf f).val.map P.toLinearMap = (spanOf f).val ↔
      spanOf (act P f) = spanOf f := by
    rw [Subtype.ext_iff]
    change _ ↔ LinearMap.range (P.toLinearMap.comp f.val) = _
    rw [LinearMap.range_comp]
    rfl
  by_cases h : spanOf (act P f) = spanOf f
  · obtain ⟨R,hR⟩ := change_onto f _ h
    rw [ite_eq_left (he.mpr h),Finset.sum_eq_single R,ite_eq_left hR]
    · intro S _ hs
      exact ite_eq_right (fun eq => hs (change_inj f (eq.trans hR.symm)))
    · simp
  · rw [ite_eq_right (mt he.mp h)]
    exact (Finset.sum_eq_zero fun R _ => ite_eq_right fun eq =>
      h ((congrArg spanOf eq.symm).trans (span_change f R))).symm

theorem fixed_rows [Fintype (Family V W)] [Fintype (Space V W)]
    (P : W ≃ₗ[F] W) (mass : Space V W → ℕ) :
    Nat.card (V ≃ₗ[F] V) *
      (∑ U : Space V W, if U.val.map P.toLinearMap = U.val then mass U else 0) =
    ∑ R : V ≃ₗ[F] V, ∑ f : Family V W, if change f R = act P f then mass (spanOf f) else 0 := by
  let g (U : Space V W) := if U.val.map P.toLinearMap = U.val then mass U else 0
  rw [Finset.sum_comm]
  calc
    _ = ∑ f : Family V W, g (spanOf f) := by
      rw [← Fintype.sum_fiberwise spanOf (fun f : Family V W => g (spanOf f)),Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      have hs (p : {f : Family V W // spanOf f = U}) : spanOf p.val = U := p.property
      rw [← fibre_size U,Nat.card_eq_fintype_card]
      simp only [hs,Finset.sum_const,Finset.card_univ,smul_eq_mul,g]
    _ = _ := Finset.sum_congr rfl fun f _ => stable_row P f _

#print axioms fixed_rows
end Gruppen2048.Binary.Fourth.Layer.Switch.Rows
