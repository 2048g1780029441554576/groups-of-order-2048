module

public import Gruppen2048.Parent

/-!
Erweiterung einer Gruppe H durch eine Gruppe der Ordnung zwei, allgemeiner Fall.

Gegeben sind ein Automorphismus τ von H und ein unter τ festes Element c mit
τ(τ(x)) · c = c · x, das heißt, τ² ist die Konjugation mit c. Das Element c muss
nicht zentral sein. Auf H × Bool entsteht eine Gruppe mit einem zusätzlichen
Erzeuger y, für den y² = c und y x y⁻¹ = τ(x) gilt. Dies ist der Schritt vom
Index zwei beim Aufbau polyzyklischer Präsentationen.
-/

@[expose] public section

namespace Gruppen2048.PcDouble

universe u

/-- Im Modell steht das Paar (x, b) für das Wort x · yᵇ. -/
structure Model {H : Type u} [Group H] (τ : H ≃* H) (c : H)
    (hτ : ∀ x, τ (τ x) * c = c * x) (hcτ : τ c = c) where
  /-- Der Anteil in H. -/
  fst : H
  /-- Gibt an, ob der Faktor y vorkommt. -/
  snd : Bool

variable {H : Type u} [Group H] {τ : H ≃* H} {c : H}
  {hτ : ∀ x, τ (τ x) * c = c * x} {hcτ : τ c = c}

/-! ### Verknüpfung, Eins und Inverses -/

instance : Mul (Model τ c hτ hcτ) :=
  ⟨fun p q =>
    ⟨p.fst * (if p.snd then τ q.fst else q.fst) * (if p.snd && q.snd then c else 1),
      p.snd ^^ q.snd⟩⟩

instance : One (Model τ c hτ hcτ) := ⟨⟨1, false⟩⟩

instance : Inv (Model τ c hτ hcτ) :=
  ⟨fun p => ⟨if p.snd then c⁻¹ * (τ p.fst)⁻¹ else p.fst⁻¹, p.snd⟩⟩

theorem mul_def (p q : Model τ c hτ hcτ) :
    p * q =
      ⟨p.fst * (if p.snd then τ q.fst else q.fst) * (if p.snd && q.snd then c else 1),
        p.snd ^^ q.snd⟩ := rfl

theorem one_def : (1 : Model τ c hτ hcτ) = ⟨1, false⟩ := rfl

theorem inv_def (p : Model τ c hτ hcτ) :
    p⁻¹ = ⟨if p.snd then c⁻¹ * (τ p.fst)⁻¹ else p.fst⁻¹, p.snd⟩ := rfl

/-- Produkt zweier Wörter ohne y. -/
theorem mk_ff (x y : H) :
    (⟨x, false⟩ : Model τ c hτ hcτ) * (⟨y, false⟩ : Model τ c hτ hcτ) =
      ⟨x * y, false⟩ := by
  simp [mul_def]

/-- Nur der rechte Faktor enthält y. -/
theorem mk_ft (x y : H) :
    (⟨x, false⟩ : Model τ c hτ hcτ) * (⟨y, true⟩ : Model τ c hτ hcτ) =
      ⟨x * y, true⟩ := by
  simp [mul_def]

/-- Nur der linke Faktor enthält y. -/
theorem mk_tf (x y : H) :
    (⟨x, true⟩ : Model τ c hτ hcτ) * (⟨y, false⟩ : Model τ c hτ hcτ) =
      ⟨x * τ y, true⟩ := by
  simp [mul_def]

/-- Beide Faktoren enthalten y, daher entsteht zusätzlich c. -/
theorem mk_tt (x y : H) :
    (⟨x, true⟩ : Model τ c hτ hcτ) * (⟨y, true⟩ : Model τ c hτ hcτ) =
      ⟨x * τ y * c, false⟩ := by
  simp [mul_def]

theorem inv_mk_false (x : H) :
    (⟨x, false⟩ : Model τ c hτ hcτ)⁻¹ = ⟨x⁻¹, false⟩ := by
  simp [inv_def]

theorem inv_mk_true (x : H) :
    (⟨x, true⟩ : Model τ c hτ hcτ)⁻¹ = ⟨c⁻¹ * (τ x)⁻¹, true⟩ := by
  simp [inv_def]

/-! ### Gruppengesetze -/

/-- In den Fällen mit zwei führenden y wird τ(τ(z)) · c = c · z benötigt. -/
theorem model_mul_assoc (p q r : Model τ c hτ hcτ) :
    p * q * r = p * (q * r) := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  rcases r with ⟨z, d⟩
  cases a <;> cases b <;> cases d <;>
    simp only [mk_ff, mk_ft, mk_tf, mk_tt, map_mul, mul_assoc, hcτ, hτ]

theorem model_one_mul (p : Model τ c hτ hcτ) : 1 * p = p := by
  rcases p with ⟨x, b⟩
  cases b <;> simp only [one_def, mk_ff, mk_ft, one_mul]

theorem model_mul_one (p : Model τ c hτ hcτ) : p * 1 = p := by
  rcases p with ⟨x, b⟩
  cases b <;> simp only [one_def, mk_ff, mk_tf, map_one, mul_one]

theorem model_inv_mul (p : Model τ c hτ hcτ) : p⁻¹ * p = 1 := by
  rcases p with ⟨x, b⟩
  cases b
  · simp only [inv_mk_false, mk_ff, one_def, inv_mul_cancel]
  · simp only [inv_mk_true, mk_tt, one_def, inv_mul_cancel_right, inv_mul_cancel]

instance : Group (Model τ c hτ hcτ) where
  mul_assoc := model_mul_assoc
  one_mul := model_one_mul
  mul_one := model_mul_one
  inv_mul_cancel := model_inv_mul

/-! ### Einbettung von H und ausgezeichneter Erzeuger -/

section Generators

variable (hτ hcτ)

/-- Die kanonische Einbettung von H in das Modell. -/
def incl : H →* Model τ c hτ hcτ where
  toFun x := ⟨x, false⟩
  map_one' := rfl
  map_mul' x y := (mk_ff x y).symm

/-- Der zusätzliche Erzeuger y. -/
def gen : Model τ c hτ hcτ := ⟨1, true⟩

theorem incl_apply (x : H) : incl hτ hcτ x = ⟨x, false⟩ := rfl

theorem incl_injective : Function.Injective (incl hτ hcτ) := by
  intro x y h
  have h' := congrArg Model.fst h
  exact h'

/-- Der Erzeuger y liegt nicht im Bild von H. -/
theorem gen_notMem_range : gen hτ hcτ ∉ (incl hτ hcτ).range := by
  intro hmem
  obtain ⟨x, h⟩ := MonoidHom.mem_range.mp hmem
  have h' := congrArg Model.snd h
  exact Bool.false_ne_true h'

/-- Normalform der Wörter, die y enthalten. -/
theorem incl_mul_gen (x : H) :
    incl hτ hcτ x * gen hτ hcτ = ⟨x, true⟩ := by
  change (⟨x, false⟩ : Model τ c hτ hcτ) * (⟨1, true⟩ : Model τ c hτ hcτ) =
    ⟨x, true⟩
  simp only [mk_ft, mul_one]

/-! ### Quadrate und Konjugation -/

/-- Die Relation y² = c. -/
theorem gen_sq : gen hτ hcτ ^ 2 = incl hτ hcτ c := by
  rw [pow_two]
  change (⟨1, true⟩ : Model τ c hτ hcτ) * (⟨1, true⟩ : Model τ c hτ hcτ) =
    ⟨c, false⟩
  simp only [mk_tt, map_one, one_mul]

/-- Das Quadrat eines beliebigen Elements der nichttrivialen Nebenklasse:
(x y)² = x · τ(x) · c. -/
theorem incl_mul_gen_sq (x : H) :
    (incl hτ hcτ x * gen hτ hcτ) ^ 2 = incl hτ hcτ (x * τ x * c) := by
  rw [incl_mul_gen, pow_two]
  exact mk_tt x x

/-- Das Inverse des Erzeugers in Normalform: y⁻¹ = c⁻¹ y. -/
theorem gen_inv : (gen hτ hcτ)⁻¹ = incl hτ hcτ c⁻¹ * gen hτ hcτ := by
  apply inv_eq_of_mul_eq_one_left
  rw [mul_assoc, ← pow_two (gen hτ hcτ), gen_sq, ← map_mul, inv_mul_cancel, map_one]

/-- Die Vertauschungsregel y x = τ(x) y. -/
theorem gen_mul_incl (x : H) :
    gen hτ hcτ * incl hτ hcτ x = incl hτ hcτ (τ x) * gen hτ hcτ := by
  change (⟨1, true⟩ : Model τ c hτ hcτ) * (⟨x, false⟩ : Model τ c hτ hcτ) =
    (⟨τ x, false⟩ : Model τ c hτ hcτ) * (⟨1, true⟩ : Model τ c hτ hcτ)
  simp only [mk_tf, mk_ft, one_mul, mul_one]

/-- Die Relation y x y⁻¹ = τ(x). -/
theorem gen_conj (x : H) :
    gen hτ hcτ * incl hτ hcτ x * (gen hτ hcτ)⁻¹ = incl hτ hcτ (τ x) :=
  mul_inv_eq_iff_eq_mul.mpr (gen_mul_incl hτ hcτ x)

/-- Die umgekehrte Konjugation y⁻¹ x y = τ⁻¹(x). -/
theorem gen_inv_conj (x : H) :
    (gen hτ hcτ)⁻¹ * incl hτ hcτ x * gen hτ hcτ = incl hτ hcτ (τ.symm x) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, gen_mul_incl, MulEquiv.apply_symm_apply]

/-- Konjugation mit einem beliebigen Element der nichttrivialen Nebenklasse. -/
theorem incl_mul_gen_conj (a x : H) :
    incl hτ hcτ a * gen hτ hcτ * incl hτ hcτ x * (incl hτ hcτ a * gen hτ hcτ)⁻¹ =
      incl hτ hcτ (a * τ x * a⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul, incl_mul_gen]
  simp only [incl_apply, mk_tf, mk_ft, inv_mul_cancel_right]

/-! ### Ordnung des Modells -/

/-- Die zugrunde liegende Menge ist H × Bool. -/
def equivProd : Model τ c hτ hcτ ≃ H × Bool where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_model : Nat.card (Model τ c hτ hcτ) = Nat.card H * 2 := by
  rw [Nat.card_congr (equivProd hτ hcτ), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end Generators

instance [Finite H] : Finite (Model τ c hτ hcτ) :=
  Finite.of_equiv (H × Bool) (equivProd hτ hcτ).symm

end Gruppen2048.PcDouble
