module

public import Gruppen2048.CubicWideSupportSum

/-! Exchange the class representatives and their transporters for
fixed sheets over a prescribed minimal base. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r h : ℕ}

noncomputable def sheetClass (x : Sheet d e h) : Types d e h := Quotient.mk _ x

theorem toRep_exists (x : Sheet d e h) : ∃ g : Changes d h, g • x = (sheetClass x).out :=
  (MulAction.mem_orbit_iff).mp ((MulAction.orbitRel_apply).mp
    (Quotient.exact (Quotient.out_eq (sheetClass x))))

noncomputable def toRep (x : Sheet d e h) := (toRep_exists x).choose

theorem toRep_smul (x : Sheet d e h) : toRep x • x = (sheetClass x).out :=
  (toRep_exists x).choose_spec

abbrev FixedSheets (a : Base d r h) (e : ℕ) (g : Changes d h) :=
  {x : Sheet d e h // Fits a x.1 ∧ g • x = x}

abbrev AtClass (a : Base d r h) (e : ℕ) :=
  Σ i : Types d e h, Transport a i.out.1

abbrev AtChange (a : Base d r h) (e : ℕ) :=
  Σ g : Changes d h, FixedSheets a e g

variable (a : Base d r h) (e : ℕ)

noncomputable def exchangeClass : AtClass a e ≃ AtChange a e where
  toFun t := by
    let x := t.2.val⁻¹ • t.1.out
    have hc : sheetClass x = t.1 := by
      refine Eq.trans ?_ (Quotient.out_eq t.1)
      exact Quotient.sound ((MulAction.orbitRel_apply).mpr ⟨t.2.val⁻¹,rfl⟩)
    have hh := t.2.property.smul t.2.val⁻¹
    rw [inv_smul_smul,← smul_base] at hh
    refine ⟨(toRep x)⁻¹*t.2.val,x,hh,?_⟩
    rw [mul_smul,inv_smul_eq_iff,toRep_smul,hc]
    exact smul_inv_smul _ _
  invFun u := by
    have hh := u.2.property.1.smul (toRep u.2.val * u.1)
    rw [← smul_base,mul_smul _ _ u.2.val,u.2.property.2,toRep_smul] at hh
    exact ⟨sheetClass u.2.val,_,hh⟩
  left_inv t := by
    have hc : sheetClass (t.2.val⁻¹ • t.1.out) = t.1 := by
      refine Eq.trans ?_ (Quotient.out_eq t.1)
      exact Quotient.sound ((MulAction.orbitRel_apply).mpr ⟨t.2.val⁻¹,rfl⟩)
    have ext (x y : AtClass a e) (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
      rcases x with ⟨i,u⟩
      rcases y with ⟨j,v⟩
      change i = j at h1
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext h2)
    exact ext _ _ hc (mul_inv_cancel_left _ _)
  right_inv u := by
    have hx : (toRep u.2.val * u.1)⁻¹ • (sheetClass u.2.val).out = u.2.val := by
      rw [inv_smul_eq_iff,mul_smul,u.2.property.2,toRep_smul]
    have ext (x y : AtChange a e) (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
      rcases x with ⟨i,v⟩
      rcases y with ⟨j,w⟩
      change i = j at h1
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext h2)
    apply ext _ _ _ hx
    change (toRep ((toRep u.2.val * u.1)⁻¹ • (sheetClass u.2.val).out))⁻¹ *
      (toRep u.2.val * u.1) = u.1
    rw [hx,inv_mul_cancel_left]

theorem extensionMass_eq :
    extensionMass a e = ∑ᶠ g : Changes d h, Nat.card (FixedSheets a e g) := by
  classical
  let := finite_basis d
  let := finite_basis h
  let : Fintype (Types d e h) := Fintype.ofFinite _
  let : Fintype (Changes d h) := Fintype.ofFinite _
  rw [extensionMass,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    ← Nat.card_sigma,← Nat.card_sigma]
  exact Nat.card_congr (exchangeClass a e)

#print axioms extensionMass_eq

end Gruppen2048.Binary.Third.Wide
