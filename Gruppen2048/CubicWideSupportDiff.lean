module

public import Gruppen2048.CubicWideSupportSelf

/-! The quotient formula in the coordinates of the supplied datum.
Only a fixed point at the minimal datum is required. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d r h k : ℕ} (A : Datum d r h) (g : A.stabilizer)

theorem rep_restriction : Nonempty (Restriction A (forget A).rep) := by
  refine Restriction.exists_of (congrArg Base.t (Base.forget_rep _).symm) ?_
  exact (show (forget A).E = (forget (forget A).rep).E from
    congrArg Base.E (Base.forget_rep _).symm).le

theorem movement_rep : movement (forget A).rep = movement A := by
  obtain ⟨R⟩ := rep_restriction A
  refine le_antisymm ?_ R.movement_le
  have he : (forget (forget A).rep).E = (forget A).E := congrArg Base.E (Base.forget_rep _)
  obtain ⟨S⟩ := Restriction.exists_of (congrArg Base.t (Base.forget_rep (forget A))) he.le
  exact S.movement_le

noncomputable def quotientSystem :=
  (system A g.val.1 g.val.2.2).map (Extension.project (middleSpace A.s) h)

noncomputable def quotientAction :=
  Interval.induced (changeCoeffs g.val.1 1) (middleSpace A.s)
    ((Intrinsic.stable_iff _ _).mpr (congrArg Base.E (exterior_stable A g)))

theorem extTerm_diff (ha : (forget A).rows = (forget A).E) (hf : ∃ x : A.space, g • x = x)
    {xs : List (First (k+1) × ℕ)} (hx : ClassList xs)
    {ys : List (First k × ℕ)} (hy : ClassList ys) :
    extTerm A (r+(k+1)) g =
      Extension.blockSum (quotientSystem A g) (quotientAction A g) xs /
        (2^(h*(k+1)) * frames (k+1) (k+1)) -
      Extension.blockSum (quotientSystem A g) (quotientAction A g) ys /
        (2^(h*k) * frames k k) := by
  obtain ⟨R⟩ := rep_restriction A
  have hh : (rootAt A g ha).hasFixed :=
    R.fixed g (lift (rootAt A g ha).stableBase) rfl rfl hf
  have he : (rootAt A g ha).projected = quotientSystem A g := by
    change (LinearMap.range (difference g.val.1 g.val.2.2) ⊔ movement (forget A).rep).map
      (Extension.project (middleSpace A.s) h) = _
    rw [movement_rep]
    rfl
  rw [extTerm_eq A g ha,FixedRoot.extensions_diff _ hh hx hy,he]
  rfl

#print axioms extTerm_diff

end Gruppen2048.Binary.Third.Wide
