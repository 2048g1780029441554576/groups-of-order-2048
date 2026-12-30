module

public import Gruppen2048.CubicTensorDefs

/-! Die Wirkung auf Unterräumen und dualen Parametern hängt nur von
der Basis der ersten Schicht ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

abbrev First (d : ℕ) := Vec d ≃ₗ[F] Vec d

def movedSpace (P : First d) (E : Submodule F (Coeffs d)) :=
  E.map (changeCoeffs P 1)

def movedDual (P : First d) (y : Coval d) : Coval d :=
  y.comp (changeCoeffs P.symm 1)

theorem movedDual_apply (P : First d) (y : Coval d) (a : Coeffs d) :
    movedDual P y (changeCoeffs P 1 a) = y a :=
  congrArg y (changeColumns_symm_left P 1 a)

theorem movedDual_iff (P : First d) (y z : Coval d) :
    movedDual P y = z ↔ ∀ a, z (changeCoeffs P 1 a) = y a := by
  constructor
  · rintro rfl
    exact movedDual_apply _ _
  · intro h
    apply LinearMap.ext
    intro a
    have hh := h (changeColumns P.symm 1 a)
    change z (changeColumns P 1 (changeColumns P.symm (LinearEquiv.symm 1) a)) = _ at hh
    rw [changeColumns_symm_right] at hh
    exact hh.symm

theorem movedDual_one (y : Coval d) : movedDual 1 y = y :=
  (movedDual_iff _ _ _).mpr fun a => congrArg y (changeColumns_refl a)

theorem movedDual_mul (P Q : First d) (y : Coval d) :
    movedDual (P*Q) y = movedDual P (movedDual Q y) := by
  apply (movedDual_iff _ _ _).mpr
  intro a
  change movedDual P (movedDual Q y) (changeColumns (Q.trans P)
    ((LinearEquiv.refl F _).trans (LinearEquiv.refl F _)) a) = _
  rw [changeColumns_trans]
  exact (movedDual_apply P _ _).trans (movedDual_apply Q _ _)

theorem movedDual_form (P : First d) (y : Coval d) (l m : Covec d) :
    dualForm (movedDual P y) (pullForm P l) (pullForm P m) = dualForm y l m := by
  rw [dualForm_apply,← change_productCol P (1 : First 1),dualForm_apply]
  exact movedDual_apply P y _

theorem movedSpace_one (E : Submodule F (Coeffs d)) : movedSpace 1 E = E := by
  have hh : changeCoeffs (1 : First d) 1 = LinearMap.id :=
    LinearMap.ext fun a => changeColumns_refl a
  rw [movedSpace,hh,Submodule.map_id]

theorem movedSpace_mul (P Q : First d) (E : Submodule F (Coeffs d)) :
    movedSpace (P*Q) E = movedSpace P (movedSpace Q E) := by
  have hh : changeCoeffs (P*Q) 1 = (changeCoeffs P 1).comp (changeCoeffs Q 1) :=
    LinearMap.ext fun a => changeColumns_trans Q P 1 1 a
  rw [movedSpace,movedSpace,movedSpace,hh,Submodule.map_comp]

theorem movedSpace_dim (P : First d) (E : Submodule F (Coeffs d)) :
    Module.finrank F (movedSpace P E) = Module.finrank F E := by
  exact (Submodule.equivMapOfInjective (changeCoeffs P 1)
    (changeColumnsEquiv P 1).injective E).finrank_eq.symm

theorem movedSpace_le (P : First d) {E : Submodule F (Coeffs d)} {y : Coval d}
    (h : E ≤ LinearMap.ker y) : movedSpace P E ≤ LinearMap.ker (movedDual P y) := by
  rintro _ ⟨a,ha,rfl⟩
  rw [LinearMap.mem_ker,movedDual_apply]
  exact h ha

theorem DualLabel.related_iff (a b : DualLabel d e) :
    a.Related b ↔ ∃ g, a.1.Admits b.1 g ∧ movedDual g.1 a.2.val = b.2.val := by
  have hz (g : Changes3 d e 1) : g.2.2 = 1 :=
    LinearEquiv.ext fun x => scalarEquiv_triv _ x
  constructor
  · rintro ⟨g,p,h⟩
    refine ⟨g,p,(movedDual_iff _ _ _).mpr ?_⟩
    have hh := (p.dual_iff _ _).mp h
    rw [hz g] at hh
    exact hh
  · rintro ⟨g,p,h⟩
    refine ⟨g,p,(p.dual_iff _ _).mpr ?_⟩
    rw [hz g]
    exact (movedDual_iff _ _ _).mp h

end Gruppen2048.Binary.Third
