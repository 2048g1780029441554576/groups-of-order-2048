module

public import Gruppen2048.CubicWideSupportFibres

/-! No extra quotient calculation is needed when the support already
has the requested dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d r h : ℕ} {u : Changes d h}

theorem FixedRoot.extensions_self (a : FixedRoot u r) :
    extensions a r = fixedTerm a.stableBase := by
  classical
  let : Fintype (FixedOver a r) := Fintype.ofFinite _
  let E : FixedOver a r :=
    ⟨⟨a.val.val.E,le_rfl,a.val.val.dim⟩,congrArg Base.E a.property⟩
  have he (W : FixedOver a r) : W = E := by
    refine Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq W.val.property.1 ?_).symm)
    exact a.val.val.dim.trans W.val.property.2.symm
  rw [extensions,finsum_eq_sum_of_fintype,Finset.sum_eq_single E]
  · exact congrArg fixedTerm (Subtype.ext (Base.ext rfl rfl))
  · exact fun W _ hn => False.elim (hn (he W))
  · simp

variable (A : Datum d r h) (g : A.stabilizer)

theorem extTerm_self (ha : (forget A).rows = (forget A).E) : extTerm A r g = A.term g := by
  let a := rootAt A g ha
  obtain ⟨Q,hQ⟩ := (move_iff A a.stableBase.val.rep 1).mp
    ((one_smul _ _).trans (Base.forget_rep _).symm)
  have he : transport hQ g = lift a.stableBase := by
    apply exterior_inj
    change (1 : Changes d h) * exterior A g * 1⁻¹ = exterior A g
    rw [one_mul,inv_one,mul_one]
  rw [extTerm_eq A g ha,FixedRoot.extensions_self,term_transport hQ g,he]
  rfl

theorem extensionMass_self (ha : (forget A).rows = (forget A).E) :
    extensionMass (forget A) r = A.linearMass := by
  let := Fintype.ofFinite A.stabilizer
  rw [extensionMass_terms,Datum.linearMass]
  exact Finset.sum_congr rfl fun g _ => extTerm_self A g ha

theorem extensionMass_zero (e : ℕ) (hn : (forget A).rows ≠ (forget A).E) :
    extensionMass (forget A) e = 0 := by
  let := Fintype.ofFinite A.stabilizer
  rw [extensionMass_terms]
  exact Finset.sum_eq_zero fun g _ => extTerm_zero A e g hn

open scoped Classical in
theorem supportTotal_self (s : Family d r) (h : ℕ) :
    supportTotal s r h =
      (∑ᶠ U : Planes s h, if (forget (datum U)).rows = middleSpace s
        then (datum U).linearMass else 0) / Nat.card (parent s) := by
  let := Fintype.ofFinite (Planes s h)
  rw [supportTotal,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  split
  · next ha => exact extensionMass_self _ ha
  · next ha => exact extensionMass_zero _ _ ha

#print axioms supportTotal_self

end Gruppen2048.Binary.Third.Wide
