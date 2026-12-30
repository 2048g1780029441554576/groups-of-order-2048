module

public import Gruppen2048.CubicSolve
public import Gruppen2048.CubicMiddleMatch

/-! Basiswechsel der ersten und zweiten Schicht führen die Lösungsräume
ineinander über. Die Dimension hängt daher nur vom Zeilenraum der
quadratischen Formen bis auf GL(d) ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- Zurückziehen eines skalaren Paares entlang zweier linearer Abbildungen. -/
def solvePull (P : Vec d →ₗ[F] Vec d) (Q : Vec e →ₗ[F] Vec e) :
    Scalars d e →ₗ[F] Scalars d e where
  toFun p := (p.1.comp Q,
    { toFun := fun x => (p.2 (P x)).comp Q
      map_add' := fun x y => by rw [map_add,map_add,LinearMap.add_comp]
      map_smul' := fun c x => by rw [map_smul,map_smul,LinearMap.smul_comp,RingHom.id_apply] })
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem solve_polar {s t : Family d e} {P : Vec d →ₗ[F] Vec d} {Q : Vec e →ₗ[F] Vec e}
    (hq : ∀ x, Q (quad s x) = quad t (P x)) (x y : Vec d) :
    Q (cross s x y + cross s y x) = cross t (P x) (P y) + cross t (P y) (P x) := by
  have hh := hq (x+y)
  rw [map_add P,motion_quad_add,motion_quad_add,map_add,map_add Q (quad s x),hq,hq] at hh
  exact add_left_cancel hh

theorem solvePull_mem {s t : Family d e} {P : Vec d →ₗ[F] Vec d} {Q : Vec e →ₗ[F] Vec e}
    (hq : ∀ x, Q (quad s x) = quad t (P x)) {p : Scalars d e} (hp : p ∈ solveSpace t) :
    solvePull P Q p ∈ solveSpace s := by
  intro x y
  change p.1 (Q (cross s x y + cross s y x)) +
    (p.2 (P x) (Q (cross s x y + cross s y x)) + p.2 (P y) (Q (quad s x))) = 0
  rw [solve_polar hq,hq]
  exact hp (P x) (P y)

/-- Zusammengehörige Basiswechsel geben einen Isomorphismus der Lösungsräume. -/
def solveMove {s t : Family d e} (P : Vec d ≃ₗ[F] Vec d) (Q : Vec e ≃ₗ[F] Vec e)
    (hq : ∀ x, Q (quad s x) = quad t (P x)) : solveSpace t ≃ₗ[F] solveSpace s where
  toFun p := ⟨solvePull P.toLinearMap Q.toLinearMap p.val,solvePull_mem hq p.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨solvePull P.symm.toLinearMap Q.symm.toLinearMap p.val,
    solvePull_mem (fun x => by
      change Q.symm (quad t x) = quad s (P.symm x)
      rw [Q.symm_apply_eq,hq,P.apply_symm_apply]) p.property⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine LinearMap.ext fun w => ?_
      change p.val.1 (Q (Q.symm w)) = _
      rw [Q.apply_symm_apply]
    · refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
      change p.val.2 (P (P.symm x)) (Q (Q.symm w)) = _
      rw [Q.apply_symm_apply,P.apply_symm_apply]
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine LinearMap.ext fun w => ?_
      change p.val.1 (Q.symm (Q w)) = _
      rw [Q.symm_apply_apply]
    · refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
      change p.val.2 (P.symm (P x)) (Q.symm (Q w)) = _
      rw [Q.symm_apply_apply,P.symm_apply_apply]

theorem solve_finrank_eq {s t : Family d e} (P : Vec d ≃ₗ[F] Vec d) (Q : Vec e ≃ₗ[F] Vec e)
    (hq : ∀ x, Q (quad s x) = quad t (P x)) :
    Module.finrank F (solveSpace s) = Module.finrank F (solveSpace t) :=
  (solveMove P Q hq).finrank_eq.symm

/-- Die Dimension hängt nur vom Zeilenraum E bis auf GL(d) ab. -/
theorem solve_finrank_middle {s t : Family d e} (P : Vec d ≃ₗ[F] Vec d)
    (he : (middleSpace s).map (changeCoeffs P 1) = middleSpace t) :
    Module.finrank F (solveSpace s) = Module.finrank F (solveSpace t) := by
  obtain ⟨Q,hQ⟩ := (middle_match_iff s t P).mp he
  exact solve_finrank_eq P Q hQ

theorem solve_finrank_same {s t : Family d e} (he : middleSpace s = middleSpace t) :
    Module.finrank F (solveSpace s) = Module.finrank F (solveSpace t) := by
  have hr (i : Fin e) : ∃ U : Vec e →ₗ[F] Vec 1,
      middleMap s U = middleMap t (middleMatchRow i) := by
    have hm : middleMap t (middleMatchRow i) ∈ middleSpace s := by
      rw [he]
      exact LinearMap.mem_range_self _ _
    exact hm
  choose U hU using hr
  obtain ⟨Q,hQ⟩ := middleMatch_equiv s t (LinearEquiv.refl F (Vec d)) (middleMatchGlue U) (by
    intro x
    funext i
    have hh := congrArg (fun a => diag a x 0) (hU i)
    simp only [middle_diag] at hh
    exact hh)
  exact solve_finrank_eq _ Q hQ

/-- Isomorphe Elterngruppen haben gleich große Lösungsräume. -/
theorem solve_finrank_twist {s t : Family d e} (a : Twist s ≃* Twist t) :
    Module.finrank F (solveSpace s) = Module.finrank F (solveSpace t) := by
  obtain ⟨Q,P,hh⟩ := twist_iso (quad_span s) (quad_span t) a
  exact solve_finrank_eq P Q hh

end Gruppen2048.Binary.Third
