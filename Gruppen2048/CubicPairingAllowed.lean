module

public import Gruppen2048.CubicPairing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Zulässige duale Parameter als Annihilator

Zu einem Basiswechsel `P` der ersten Schicht und einer Tensorabbildung `t`
bilden die zulässigen dualen Parameter einen Unterraum `allowed P t`.
Zulässig bedeutet: fest unter `P`, verträglich mit dem Träger `tensorSpan t`
und verschwindend auf dem Zeilenraum `tensorRows t`. Alle drei Bedingungen
sind linear. Daher ist `allowed P t` der Annihilator eines expliziten
Unterraums `restrictions P t` der Koeffizientenspalten.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d : ℕ}

/-! ### Allgemeine Hilfsaussagen über Linearformen -/

/-- Eine Linearform liegt genau dann im Annihilator von `W`, wenn `W` in
ihrem Kern enthalten ist. -/
theorem mem_annihilator_iff_le_ker {V : Type*} [AddCommGroup V] [Module F V]
    (W : Submodule F V) (y : Module.Dual F V) :
    y ∈ W.dualAnnihilator ↔ W ≤ LinearMap.ker y := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h a ha
    exact LinearMap.mem_ker.mpr (h a ha)
  · intro h a ha
    exact LinearMap.mem_ker.mp (h ha)

/-- Eine Linearform verschwindet genau dann auf allen Verschiebungen
`R a - a`, wenn sie unter `R` fest bleibt. -/
theorem range_sub_id_le_ker_iff {V : Type*} [AddCommGroup V] [Module F V]
    (R : V →ₗ[F] V) (y : Module.Dual F V) :
    LinearMap.range (R - LinearMap.id) ≤ LinearMap.ker y ↔
      ∀ a, y (R a) = y a := by
  constructor
  · intro h a
    have hh := h (LinearMap.mem_range_self (R - LinearMap.id) a)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      sub_eq_zero] at hh
    exact hh
  · rintro h _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      h a, sub_self]

/-- Das Verschwinden auf `a - c • b` als Gleichung zwischen Werten. -/
theorem dual_sub_smul_eq_zero_iff {V : Type*} [AddCommGroup V] [Module F V]
    (y : Module.Dual F V) (a b : V) (c : F) :
    y (a - c • b) = 0 ↔ y a = c * y b := by
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]

/-! ### Die Einschränkungen durch den Träger -/

/-- Der von allen Spalten `p.1 * m - p.2 • m * m` mit `p ∈ tensorSpan t`
erzeugte Unterraum. -/
def supportRows (t : TensorFn d) : Submodule F (Coeffs d) :=
  Submodule.span F
    {a : Coeffs d | ∃ p ∈ tensorSpan t, ∃ m : Covec d,
      productCol p.1 m - p.2 • productCol m m = a}

/-- Die Erzeuger liegen in `supportRows t`. -/
theorem supportRow_mem {t : TensorFn d} {p : Target d} (hp : p ∈ tensorSpan t)
    (m : Covec d) :
    productCol p.1 m - p.2 • productCol m m ∈ supportRows t := by
  unfold supportRows
  exact Submodule.subset_span ⟨p, hp, m, rfl⟩

/-- Die Trägerbedingung, ausgedrückt durch Werte auf Produktspalten. -/
theorem supported_dual_iff (y : Coval d) (L : Submodule F (Target d)) :
    supported (dualFormEquiv y) L ↔
      ∀ p ∈ L, ∀ m : Covec d,
        y (productCol p.1 m) = p.2 * y (productCol m m) :=
  Iff.rfl

/-- Die Trägerbedingung ist das Verschwinden auf `supportRows t`. -/
theorem supportRows_le_ker_iff (t : TensorFn d) (y : Coval d) :
    supportRows t ≤ LinearMap.ker y ↔
      supported (dualFormEquiv y) (tensorSpan t) := by
  rw [supported_dual_iff]
  constructor
  · intro h p hp m
    exact (dual_sub_smul_eq_zero_iff y (productCol p.1 m) (productCol m m) p.2).mp
      (LinearMap.mem_ker.mp (h (supportRow_mem hp m)))
  · intro h
    unfold supportRows
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, m, rfl⟩
    change y (productCol p.1 m - p.2 • productCol m m) = 0
    exact (dual_sub_smul_eq_zero_iff y (productCol p.1 m) (productCol m m) p.2).mpr
      (h p hp m)

/-! ### Die Einschränkungen durch den Basiswechsel -/

/-- Fest unter `P` zu sein bedeutet, auf allen Verschiebungen der
Koeffizientenspalten zu verschwinden. -/
theorem motion_le_ker_iff (P : First d) (y : Coval d) :
    LinearMap.range
        ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ≤
        LinearMap.ker y ↔
      movedDual P y = y :=
  (range_sub_id_le_ker_iff (changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) y).trans
    (movedDual_iff P y y).symm

/-! ### Der Raum aller Einschränkungen und sein Annihilator -/

/-- Die Summe aus dem Zeilenraum, den Verschiebungen unter `P` und den
Einschränkungen durch den Träger. -/
def restrictions (P : First d) (t : TensorFn d) : Submodule F (Coeffs d) :=
  tensorRows t ⊔
    LinearMap.range
      ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔
    supportRows t

/-- Der Raum der Einschränkungen liegt genau dann in `W`, wenn alle drei
Summanden in `W` liegen. -/
theorem restrictions_le_iff (P : First d) (t : TensorFn d)
    (W : Submodule F (Coeffs d)) :
    restrictions P t ≤ W ↔
      tensorRows t ≤ W ∧
        LinearMap.range
          ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ≤ W ∧
        supportRows t ≤ W := by
  unfold restrictions
  rw [sup_le_iff, sup_le_iff, and_assoc]

/-- Der Unterraum der zulässigen dualen Parameter. Die Beschreibung durch
die drei einzelnen Bedingungen steht in `mem_allowed`. -/
def allowed (P : First d) (t : TensorFn d) : Submodule F (Coval d) :=
  (restrictions P t).dualAnnihilator

/-- Die zulässigen Parameter bilden den Annihilator der Einschränkungen. -/
theorem allowed_eq (P : First d) (t : TensorFn d) :
    allowed P t = (restrictions P t).dualAnnihilator :=
  rfl

/-- Zulässig sind genau die unter `P` festen Parameter, die die
Trägerbedingung erfüllen und auf dem Zeilenraum verschwinden. -/
theorem mem_allowed (P : First d) (t : TensorFn d) (y : Coval d) :
    y ∈ allowed P t ↔
      movedDual P y = y ∧
        supported (dualFormEquiv y) (tensorSpan t) ∧
        tensorRows t ≤ LinearMap.ker y := by
  constructor
  · intro h
    have hle : restrictions P t ≤ LinearMap.ker y :=
      (mem_annihilator_iff_le_ker (restrictions P t) y).mp h
    obtain ⟨hr, hm, hs⟩ :=
      (restrictions_le_iff P t (LinearMap.ker y)).mp hle
    exact ⟨(motion_le_ker_iff P y).mp hm, (supportRows_le_ker_iff t y).mp hs, hr⟩
  · rintro ⟨hm, hs, hr⟩
    have hle : restrictions P t ≤ LinearMap.ker y :=
      (restrictions_le_iff P t (LinearMap.ker y)).mpr
        ⟨hr, (motion_le_ker_iff P y).mpr hm, (supportRows_le_ker_iff t y).mpr hs⟩
    exact (mem_annihilator_iff_le_ker (restrictions P t) y).mpr hle

/-- Die Dimensionen der Einschränkungen und der zulässigen Parameter
ergänzen sich zur Dimension des Koeffizientenraums. -/
theorem finrank_restrictions_add_allowed (P : First d) (t : TensorFn d) :
    Module.finrank F (restrictions P t) + Module.finrank F (allowed P t) =
      Module.finrank F (Coeffs d) :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq (restrictions P t)

end Gruppen2048.Binary.Third.Pairing
