module

public import Gruppen2048.CubicTensorDefs

/-! Transport der Tensorabbildungen unter einem Basiswechsel. Die Gruppe der
linearen Automorphismen wirkt auf den Tensorabbildungen; Trägerraum,
Polarform, Tensorgesetz und Zeilenraumbedingung werden dabei mitgeführt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Das Inverse der Identität wirkt trivial. -/
private theorem tensorAux_one_symm (v : Vec d) :
    (1 : Vec d ≃ₗ[F] Vec d).symm v = v :=
  (LinearEquiv.symm_apply_eq _).2 rfl

/-- Das Inverse eines Produkts wirkt in umgekehrter Reihenfolge. -/
private theorem tensorAux_mul_symm (P Q : Vec d ≃ₗ[F] Vec d) (v : Vec d) :
    (P * Q).symm v = Q.symm (P.symm v) := by
  apply (LinearEquiv.symm_apply_eq _).2
  change v = P (Q (Q.symm (P.symm v)))
  simp only [LinearEquiv.apply_symm_apply]

/-- Der Rückzug längs der Identität ist die Identität. -/
theorem pullPair_one (x : Target d) :
    pullPair (1 : Vec d ≃ₗ[F] Vec d) x = x := by
  apply Prod.ext
  · apply LinearMap.ext
    intro v
    change x.1 ((1 : Vec d ≃ₗ[F] Vec d).symm v) = x.1 v
    rw [tensorAux_one_symm]
  · rfl

/-- Der Rückzug ist multiplikativ im Basiswechsel. -/
theorem pullPair_mul (P Q : Vec d ≃ₗ[F] Vec d) (x : Target d) :
    pullPair (P * Q) x = pullPair P (pullPair Q x) := by
  apply Prod.ext
  · apply LinearMap.ext
    intro v
    change x.1 ((P * Q).symm v) = x.1 (Q.symm (P.symm v))
    rw [tensorAux_mul_symm]
  · rfl

/-- Die Identität bewegt keine Tensorabbildung. -/
theorem tensorMove_one (t : TensorFn d) :
    tensorMove (1 : Vec d ≃ₗ[F] Vec d) t = t := by
  funext x
  change pullPair (1 : Vec d ≃ₗ[F] Vec d)
    (t ((1 : Vec d ≃ₗ[F] Vec d).symm x)) = t x
  rw [tensorAux_one_symm, pullPair_one]

/-- Der Transport ist eine Linkswirkung. -/
theorem tensorMove_mul (P Q : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) :
    tensorMove (P * Q) t = tensorMove P (tensorMove Q t) := by
  funext x
  change pullPair (P * Q) (t ((P * Q).symm x)) =
    pullPair P (pullPair Q (t (Q.symm (P.symm x))))
  rw [tensorAux_mul_symm, pullPair_mul]

/-- Der inverse Basiswechsel macht den Transport rückgängig. -/
theorem tensorMove_inv_left (P : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) :
    tensorMove (P⁻¹) (tensorMove P t) = t := by
  rw [← tensorMove_mul, inv_mul_cancel, tensorMove_one]

/-- Der Transport macht den inversen Basiswechsel rückgängig. -/
theorem tensorMove_inv_right (P : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) :
    tensorMove P (tensorMove (P⁻¹) t) = t := by
  rw [← tensorMove_mul, mul_inv_cancel, tensorMove_one]

/-- Das Bild der transportierten Abbildung ist das zurückgezogene Bild. -/
theorem tensorMove_range (P : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) :
    Set.range (tensorMove P t) = (pullPair P) '' (Set.range t) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨t (P.symm x), ⟨P.symm x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨P x, ?_⟩
    change pullPair P (t (P.symm (P x))) = pullPair P (t x)
    rw [LinearEquiv.symm_apply_apply]

/-- Der Trägerraum wird durch den Rückzug transportiert. -/
theorem tensorMove_span (P : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) :
    tensorSpan (tensorMove P t) = (tensorSpan t).map (pullPair P) := by
  change Submodule.span F (Set.range (tensorMove P t)) =
    (Submodule.span F (Set.range t)).map (pullPair P)
  rw [tensorMove_range]
  exact (Submodule.map_span _ _).symm

/-- Die Polarform der transportierten Abbildung ist die transportierte
Polarform. -/
theorem tensorMove_pol (P : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) (x y : Vec d) :
    tensorPol (tensorMove P t) x y =
      pullPair P (tensorPol t (P.symm x) (P.symm y)) := by
  change pullPair P (t (P.symm (x + y))) - pullPair P (t (P.symm x)) -
      pullPair P (t (P.symm y)) =
    pullPair P (t (P.symm x + P.symm y) - t (P.symm x) - t (P.symm y))
  rw [map_add P.symm, map_sub, map_sub]

/-- Das Tensorgesetz bleibt unter dem Basiswechsel erhalten. -/
theorem tensorMove_law (P : Vec d ≃ₗ[F] Vec d) {t : TensorFn d}
    (h : tensorLaw t) : tensorLaw (tensorMove P t) := by
  intro x y
  rw [tensorMove_pol]
  exact h (P.symm x) (P.symm y)

/-- Das Tensorgesetz gilt genau dann, wenn es nach dem Basiswechsel gilt. -/
theorem tensorMove_law_iff (P : Vec d ≃ₗ[F] Vec d) (t : TensorFn d) :
    tensorLaw (tensorMove P t) ↔ tensorLaw t := by
  constructor
  · intro h
    have hh := tensorMove_law (P⁻¹) h
    rw [tensorMove_inv_left] at hh
    exact hh
  · intro h
    exact tensorMove_law P h

/-- Die Zeilenraumbedingung wird mit dem Koeffizientenraum transportiert. -/
theorem tensorMove_inside (P : Vec d ≃ₗ[F] Vec d) {t : TensorFn d}
    {E : Submodule F (Coeffs d)} (h : tensorIn t E) :
    tensorIn (tensorMove P t) (E.map (changeCoeffs P 1)) := by
  intro U
  obtain ⟨a, ha, hh⟩ := h (U.comp (pullPair P))
  refine ⟨changeCoeffs P 1 a, Submodule.mem_map.2 ⟨a, ha, rfl⟩, ?_⟩
  intro x
  change diag (changeColumns P (1 : Vec 1 ≃ₗ[F] Vec 1) a) x =
    U (pullPair P (t (P.symm x)))
  rw [changeColumns_apply, scalarEquiv_triv]
  exact hh (P.symm x)

/-- Ein nichttrivialer Trägerraum bleibt nichttrivial. -/
theorem tensorMove_nz (P : Vec d ≃ₗ[F] Vec d) {t : TensorFn d}
    (h : tensorSpan t ≠ ⊥) : tensorSpan (tensorMove P t) ≠ ⊥ := by
  intro hz
  apply h
  have hs := tensorMove_span (P⁻¹) (tensorMove P t)
  rw [tensorMove_inv_left, hz, Submodule.map_bot] at hs
  exact hs

end Gruppen2048.Binary.Third
