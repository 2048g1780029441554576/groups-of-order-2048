module

public import Gruppen2048.CubicWideStableSplit
public import Gruppen2048.CubicSectionCount

/-! Compute the contribution of a single stable minimal base from
the quotient action and its projected movement system. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.FixedRoot

open Pairing

variable {d e r h k : ℕ} {g : Changes d h} (a : FixedRoot g r)

def stableBase : Stable g r := ⟨a.val.val,a.property⟩

def hasFixed : Prop := ∃ x : a.stableBase.val.rep.space, lift a.stableBase • x = x

theorem stableRows : Interval.Stable (changeCoeffs g.1 1) a.val.val.E :=
  (Intrinsic.stable_iff _ _).mpr (congrArg Base.E a.property)

noncomputable def induced := Interval.induced (changeCoeffs g.1 1) a.val.val.E a.stableRows

theorem induced_inj : Function.Injective a.induced :=
  Interval.induced_inj _ (changeColumnsEquiv g.1 (1 : First 1)).injective _ _

noncomputable def projected :=
  (Wide.system a.val.val.rep g.1 g.2).map (Extension.project a.val.val.E h)

noncomputable def overEquiv (hr : r ≤ e) :
    FixedOver a e ≃ Interval.Planes a.induced (e-r) where
  toFun E := ⟨E.val.val.map a.val.val.E.mkQ,
    Interval.stable_map _ _ _ _ ((Intrinsic.stable_iff _ _).mpr E.property),
    (Interval.finrank_map_eq _ _ E.val.property.1 E.val.property.2).trans
      (by rw [a.val.val.dim])⟩
  invFun W := ⟨⟨W.val.comap a.val.val.E.mkQ,Interval.le_comap _ _,
    Interval.finrank_comap_eq _ _ (a.val.val.dim.le.trans hr)
      (by rw [a.val.val.dim]; exact W.property.2)⟩,
    (Intrinsic.stable_iff _ _).mp (Interval.stable_comap _ _ _ _ W.property.1)⟩
  left_inv E := Subtype.ext (Subtype.ext (Interval.comap_map _ _ E.val.property.1))
  right_inv W := Subtype.ext (Interval.map_comap _ _)

theorem term_eq (hf : a.hasFixed) (E : FixedOver a e) :
    fixedTerm (expandFixed a E) =
      Extension.weight a.projected (E.val.val.map a.val.val.E.mkQ) := by
  obtain ⟨R⟩ := Restriction.of_expand a.val E.val
  have he : middleSpace (expand a.val E.val).rep.s = E.val.val :=
    congrArg Base.E (Base.forget_rep _)
  have ht := R.term_eq (lift a.stableBase) (lift (expandFixed a E)) rfl rfl hf
    a.val.val.E (by rw [he]; exact E.val.property.1)
  rw [he] at ht
  exact ht

theorem extensions_eq (hr : r ≤ e) (hf : a.hasFixed) :
    extensions a e = ∑ᶠ W : Interval.Planes a.induced (e-r),
      Extension.weight a.projected W.val := by
  classical
  have : Finite (Submodule F (Coeffs d ⧸ a.val.val.E)) := Interval.finite_submodules_split
  let : Fintype (FixedOver a e) := Fintype.ofFinite _
  let : Fintype (Interval.Planes a.induced (e-r)) := Fintype.ofFinite _
  rw [extensions,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (a.overEquiv hr) _ _ (a.term_eq hf)

theorem extensions_diff (hf : a.hasFixed)
    {xs : List (First (k+1) × ℕ)} (hx : ClassList xs)
    {ys : List (First k × ℕ)} (hy : ClassList ys) :
    extensions a (r+(k+1)) =
      Extension.blockSum a.projected a.induced xs / (2^(h*(k+1)) * frames (k+1) (k+1)) -
      Extension.blockSum a.projected a.induced ys / (2^(h*k) * frames k k) := by
  rw [a.extensions_eq (by omega) hf,Nat.add_sub_cancel_left]
  exact Extension.planes_diff _ _ a.induced_inj hx hy

#print axioms extensions_diff

end Gruppen2048.Binary.Third.Wide.FixedRoot
