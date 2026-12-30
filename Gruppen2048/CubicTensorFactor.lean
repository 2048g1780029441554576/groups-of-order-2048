module

public import Gruppen2048.CubicTensorDefs

/-!
# Faktorisierung von Tensorabbildungen über die mittlere Schicht

Liegen alle skalaren Bilder einer Abbildung `t : TensorFn d` im Zeilenraum
der mittleren Schicht von `s`, so entsteht `t` aus einer Quadratabbildung `S`
und einer Wirkung `B`. Umgekehrt erfüllt jede so gebildete Abbildung diese
Bedingung, und `S` und `B` sind durch `t` eindeutig bestimmt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Auswertung der ersten Komponente an der Stelle `y`, mit Ziel `Vec 1`. -/
def factorEval (y : Vec d) : Target d →ₗ[F] Vec 1 where
  toFun p := fromField (p.1 y)
  map_add' p q := by
    simp only [Prod.fst_add, LinearMap.add_apply, map_add]
  map_smul' c p := by
    simp only [Prod.smul_fst, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Projektion auf die skalare Komponente, mit Ziel `Vec 1`. -/
def factorScalar : Target d →ₗ[F] Vec 1 where
  toFun p := fromField p.2
  map_add' p q := by
    simp only [Prod.snd_add, map_add]
  map_smul' c p := by
    simp only [Prod.smul_snd, map_smul, RingHom.id_apply]

theorem toField_factorEval (y : Vec d) (p : Target d) :
    toField (factorEval y p) = p.1 y := toField_from (p.1 y)

theorem toField_factorScalar (p : Target d) :
    toField (factorScalar p) = p.2 := toField_from p.2

/-- Die Auswertung ist additiv in der Stelle. -/
theorem factorEval_add (y z : Vec d) (p : Target d) :
    factorEval (y + z) p = factorEval y p + factorEval z p := by
  change fromField (p.1 (y + z)) = fromField (p.1 y) + fromField (p.1 z)
  simp only [map_add]

/-- Die Auswertung ist homogen in der Stelle. -/
theorem factorEval_smul (c : F) (y : Vec d) (p : Target d) :
    factorEval (c • y) p = c • factorEval y p := by
  change fromField (p.1 (c • y)) = c • fromField (p.1 y)
  simp only [map_smul]

/-- Die erste Komponente von `tensorFn` wird durch die Wirkung gegeben. -/
theorem factor_fst (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (x y : Vec d) :
    (tensorFn s S B x).1 y = toField (B y (quad s x)) := rfl

/-- Die zweite Komponente von `tensorFn` wird durch die Quadrate gegeben. -/
theorem factor_snd (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (x : Vec d) :
    (tensorFn s S B x).2 = toField (S (quad s x)) := rfl

/-- Jedes skalare Bild von `t` faktorisiert linear über `quad s`. -/
theorem factor_row (s : Family d e) (t : TensorFn d)
    (h : tensorIn t (middleSpace s)) (U : Target d →ₗ[F] Vec 1) :
    ∃ V : Vec e →ₗ[F] Vec 1, ∀ x, V (quad s x) = U (t x) := by
  obtain ⟨a, ha, hd⟩ := h U
  obtain ⟨V, rfl⟩ := ha
  exact ⟨V, fun x => (middle_diag s V x).symm.trans (hd x)⟩

/-- Eine Abbildung, deren skalare Bilder im Zeilenraum der mittleren Schicht
liegen, stammt von einer Quadratabbildung und einer Wirkung. -/
theorem tensor_factor (s : Family d e) (t : TensorFn d)
    (h : tensorIn t (middleSpace s)) :
    ∃ (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1), t = tensorFn s S B := by
  obtain ⟨S, hS⟩ := factor_row s t h factorScalar
  have hex : ∀ y : Vec d, ∃ V : Vec e →ₗ[F] Vec 1,
      ∀ x, V (quad s x) = factorEval y (t x) :=
    fun y => factor_row s t h (factorEval y)
  choose b hb using hex
  -- Die Eindeutigkeit auf den Werten von `quad s` liefert die Linearität.
  have hadd : ∀ y z : Vec d, b (y + z) = b y + b z := by
    intro y z
    refine middleMatch_ext s _ _ fun x => ?_
    rw [LinearMap.add_apply, hb, hb, hb]
    exact factorEval_add y z (t x)
  have hsmul : ∀ (c : F) (y : Vec d), b (c • y) = c • b y := by
    intro c y
    refine middleMatch_ext s _ _ fun x => ?_
    rw [LinearMap.smul_apply, hb, hb]
    exact factorEval_smul c y (t x)
  let B : Vec d →ₗ[F] (Vec e →ₗ[F] Vec 1) :=
    { toFun := b
      map_add' := hadd
      map_smul' := fun c y => hsmul c y }
  refine ⟨S, B, ?_⟩
  funext x
  refine Prod.ext (LinearMap.ext fun y => ?_) ?_
  · rw [factor_fst]
    change (t x).1 y = toField (b y (quad s x))
    rw [hb, toField_factorEval]
  · rw [factor_snd, hS, toField_factorScalar]

/-- Alle skalaren Bilder von `tensorFn s S B` liegen im Zeilenraum
der mittleren Schicht. -/
theorem tensor_inside (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) : tensorIn (tensorFn s S B) (middleSpace s) := by
  intro U
  refine ⟨middleMap s (U.comp (supportMap S B)),
    LinearMap.mem_range_self (middleMap s) _, fun x => ?_⟩
  exact middle_diag s (U.comp (supportMap S B)) x

/-- Die Bedingung an die skalaren Bilder beschreibt genau die Abbildungen
der Form `tensorFn s S B`. -/
theorem tensor_factor_iff (s : Family d e) (t : TensorFn d) :
    tensorIn t (middleSpace s) ↔
      ∃ (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1), t = tensorFn s S B := by
  constructor
  · exact tensor_factor s t
  · rintro ⟨S, B, rfl⟩
    exact tensor_inside s S B

/-- Quadratabbildung und Wirkung sind durch `tensorFn` eindeutig bestimmt. -/
theorem tensor_factor_unique (s : Family d e) (S S' : Vec e →ₗ[F] Vec 1)
    (B B' : ActionData d e 1) (h : tensorFn s S B = tensorFn s S' B') :
    S = S' ∧ B = B' := by
  constructor
  · refine middleMatch_ext s _ _ fun x => toField_inj ?_
    rw [← factor_snd s S B x, ← factor_snd s S' B' x, h]
  · refine LinearMap.ext fun y => middleMatch_ext s _ _ fun x => toField_inj ?_
    rw [← factor_fst s S B x y, ← factor_fst s S' B' x y, h]

end Gruppen2048.Binary.Third
