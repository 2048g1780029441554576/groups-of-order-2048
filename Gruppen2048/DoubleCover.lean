module

public import Gruppen2048.Parent

/-!
Allgemeine Erweiterung einer Gruppe H durch eine Gruppe der Ordnung zwei.

Gegeben sind ein Automorphismus τ mit τ² = 1 und ein zentrales, unter τ festes
Element c. Auf H × Bool entsteht eine Gruppe mit einem Erzeuger y, für den
y² = c und y x y⁻¹ = τ x gilt. Jede endliche Gruppe der Ordnung 2 · |H| mit
denselben Relationen ist zu diesem Modell isomorph, und zwar verträglich mit
der Einbettung von H und mit dem ausgezeichneten Element.
-/

@[expose] public section

namespace Gruppen2048.DoubleCover

universe u v w

/-- Im Modell steht das Paar (x, b) für das Wort x · yᵇ. -/
structure Model {H : Type u} [Group H] (τ : H ≃* H) (c : H)
    (hτ : ∀ x, τ (τ x) = x) (hc : ∀ x, c * x = x * c) (hcτ : τ c = c) where
  /-- Der Anteil in H. -/
  fst : H
  /-- Gibt an, ob der Faktor y vorkommt. -/
  snd : Bool

variable {H : Type u} [Group H] {τ : H ≃* H} {c : H}
  {hτ : ∀ x, τ (τ x) = x} {hc : ∀ x, c * x = x * c} {hcτ : τ c = c}

/-! ### Verknüpfung, Eins und Inverses -/

instance : Mul (Model τ c hτ hc hcτ) :=
  ⟨fun p q =>
    ⟨p.fst * (if p.snd then τ q.fst else q.fst) * (if p.snd && q.snd then c else 1),
      p.snd ^^ q.snd⟩⟩

instance : One (Model τ c hτ hc hcτ) := ⟨⟨1, false⟩⟩

instance : Inv (Model τ c hτ hc hcτ) :=
  ⟨fun p => ⟨if p.snd then c⁻¹ * (τ p.fst)⁻¹ else p.fst⁻¹, p.snd⟩⟩

theorem mul_def (p q : Model τ c hτ hc hcτ) :
    p * q =
      ⟨p.fst * (if p.snd then τ q.fst else q.fst) * (if p.snd && q.snd then c else 1),
        p.snd ^^ q.snd⟩ := rfl

theorem one_def : (1 : Model τ c hτ hc hcτ) = ⟨1, false⟩ := rfl

theorem inv_def (p : Model τ c hτ hc hcτ) :
    p⁻¹ = ⟨if p.snd then c⁻¹ * (τ p.fst)⁻¹ else p.fst⁻¹, p.snd⟩ := rfl

/-- Produkt zweier Wörter ohne y. -/
theorem mk_ff (x y : H) :
    (⟨x, false⟩ : Model τ c hτ hc hcτ) * (⟨y, false⟩ : Model τ c hτ hc hcτ) =
      ⟨x * y, false⟩ := by
  simp [mul_def]

/-- Nur der rechte Faktor enthält y. -/
theorem mk_ft (x y : H) :
    (⟨x, false⟩ : Model τ c hτ hc hcτ) * (⟨y, true⟩ : Model τ c hτ hc hcτ) =
      ⟨x * y, true⟩ := by
  simp [mul_def]

/-- Nur der linke Faktor enthält y. -/
theorem mk_tf (x y : H) :
    (⟨x, true⟩ : Model τ c hτ hc hcτ) * (⟨y, false⟩ : Model τ c hτ hc hcτ) =
      ⟨x * τ y, true⟩ := by
  simp [mul_def]

/-- Beide Faktoren enthalten y, daher entsteht zusätzlich c. -/
theorem mk_tt (x y : H) :
    (⟨x, true⟩ : Model τ c hτ hc hcτ) * (⟨y, true⟩ : Model τ c hτ hc hcτ) =
      ⟨x * τ y * c, false⟩ := by
  simp [mul_def]

theorem inv_mk_false (x : H) :
    (⟨x, false⟩ : Model τ c hτ hc hcτ)⁻¹ = ⟨x⁻¹, false⟩ := by
  simp [inv_def]

theorem inv_mk_true (x : H) :
    (⟨x, true⟩ : Model τ c hτ hc hcτ)⁻¹ = ⟨c⁻¹ * (τ x)⁻¹, true⟩ := by
  simp [inv_def]

/-! ### Gruppengesetze -/

theorem model_mul_assoc (p q r : Model τ c hτ hc hcτ) :
    p * q * r = p * (q * r) := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  rcases r with ⟨z, d⟩
  cases a <;> cases b <;> cases d <;>
    simp only [mk_ff, mk_ft, mk_tf, mk_tt, map_mul, hτ, hcτ, mul_assoc, hc z]

theorem model_one_mul (p : Model τ c hτ hc hcτ) : 1 * p = p := by
  rcases p with ⟨x, b⟩
  cases b <;> simp only [one_def, mk_ff, mk_ft, one_mul]

theorem model_mul_one (p : Model τ c hτ hc hcτ) : p * 1 = p := by
  rcases p with ⟨x, b⟩
  cases b <;> simp only [one_def, mk_ff, mk_tf, map_one, mul_one]

theorem model_inv_mul (p : Model τ c hτ hc hcτ) : p⁻¹ * p = 1 := by
  rcases p with ⟨x, b⟩
  cases b
  · simp only [inv_mk_false, mk_ff, one_def, inv_mul_cancel]
  · simp only [inv_mk_true, mk_tt, one_def, inv_mul_cancel_right, inv_mul_cancel]

instance : Group (Model τ c hτ hc hcτ) where
  mul_assoc := model_mul_assoc
  one_mul := model_one_mul
  mul_one := model_mul_one
  inv_mul_cancel := model_inv_mul

/-! ### Einbettung von H und ausgezeichneter Erzeuger -/

section Generators

variable (hτ hc hcτ)

/-- Die kanonische Einbettung von H in das Modell. -/
def incl : H →* Model τ c hτ hc hcτ where
  toFun x := ⟨x, false⟩
  map_one' := rfl
  map_mul' x y := (mk_ff x y).symm

/-- Der zusätzliche Erzeuger y. -/
def gen : Model τ c hτ hc hcτ := ⟨1, true⟩

theorem incl_apply (x : H) : incl hτ hc hcτ x = ⟨x, false⟩ := rfl

theorem incl_injective : Function.Injective (incl hτ hc hcτ) := by
  intro x y h
  have h' := congrArg Model.fst h
  exact h'

/-- Der Erzeuger y liegt nicht im Bild von H. -/
theorem gen_notMem_range : gen hτ hc hcτ ∉ (incl hτ hc hcτ).range := by
  intro hmem
  obtain ⟨x, h⟩ := MonoidHom.mem_range.mp hmem
  have h' := congrArg Model.snd h
  exact Bool.false_ne_true h'

/-- Normalform der Wörter, die y enthalten. -/
theorem incl_mul_gen (x : H) :
    incl hτ hc hcτ x * gen hτ hc hcτ = ⟨x, true⟩ := by
  change (⟨x, false⟩ : Model τ c hτ hc hcτ) * (⟨1, true⟩ : Model τ c hτ hc hcτ) =
    ⟨x, true⟩
  simp only [mk_ft, mul_one]

/-- Die Relation y² = c. -/
theorem gen_sq : gen hτ hc hcτ ^ 2 = incl hτ hc hcτ c := by
  rw [pow_two]
  change (⟨1, true⟩ : Model τ c hτ hc hcτ) * (⟨1, true⟩ : Model τ c hτ hc hcτ) =
    ⟨c, false⟩
  simp only [mk_tt, map_one, one_mul]

/-- Die Vertauschungsregel y x = τ(x) y. -/
theorem gen_mul_incl (x : H) :
    gen hτ hc hcτ * incl hτ hc hcτ x = incl hτ hc hcτ (τ x) * gen hτ hc hcτ := by
  change (⟨1, true⟩ : Model τ c hτ hc hcτ) * (⟨x, false⟩ : Model τ c hτ hc hcτ) =
    (⟨τ x, false⟩ : Model τ c hτ hc hcτ) * (⟨1, true⟩ : Model τ c hτ hc hcτ)
  simp only [mk_tf, mk_ft, one_mul, mul_one]

/-- Die Relation y x y⁻¹ = τ(x). -/
theorem gen_conj (x : H) :
    gen hτ hc hcτ * incl hτ hc hcτ x * (gen hτ hc hcτ)⁻¹ = incl hτ hc hcτ (τ x) :=
  mul_inv_eq_iff_eq_mul.mpr (gen_mul_incl hτ hc hcτ x)

/-! ### Ordnung des Modells -/

/-- Die zugrunde liegende Menge ist H × Bool. -/
def equivProd : Model τ c hτ hc hcτ ≃ H × Bool where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_model : Nat.card (Model τ c hτ hc hcτ) = Nat.card H * 2 := by
  rw [Nat.card_congr (equivProd hτ hc hcτ), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end Generators

instance [Finite H] : Finite (Model τ c hτ hc hcτ) :=
  Finite.of_equiv (H × Bool) (equivProd hτ hc hcτ).symm

/-- Homomorphismen aus dem Modell sind durch H und y eindeutig bestimmt. -/
theorem hom_ext {K : Type w} [Group K] {f g : Model τ c hτ hc hcτ →* K}
    (h : ∀ x, f (incl hτ hc hcτ x) = g (incl hτ hc hcτ x))
    (hg : f (gen hτ hc hcτ) = g (gen hτ hc hcτ)) : f = g := by
  apply MonoidHom.ext
  rintro ⟨x, b⟩
  cases b
  · exact h x
  · rw [← incl_mul_gen hτ hc hcτ x, map_mul, map_mul, h, hg]

/-! ### Auswertung der Wörter in einer beliebigen Gruppe -/

variable {G : Type v} [Group G]

/-- Das Wort (x, b) wird zu i(x) · tᵇ ausgewertet. -/
def evalWord (i : H →* G) (t : G) (p : Model τ c hτ hc hcτ) : G :=
  i p.fst * (if p.snd then t else 1)

theorem evalWord_false (i : H →* G) (t : G) (x : H) :
    evalWord i t (⟨x, false⟩ : Model τ c hτ hc hcτ) = i x := by
  simp [evalWord]

theorem evalWord_true (i : H →* G) (t : G) (x : H) :
    evalWord i t (⟨x, true⟩ : Model τ c hτ hc hcτ) = i x * t := by
  simp [evalWord]

theorem evalWord_one (i : H →* G) (t : G) :
    evalWord i t (1 : Model τ c hτ hc hcτ) = 1 := by
  rw [one_def, evalWord_false, map_one]

/-- Aus den beiden Relationen folgt die Multiplikativität der Auswertung. -/
theorem evalWord_mul {i : H →* G} {t : G} (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) (p q : Model τ c hτ hc hcτ) :
    evalWord i t (p * q) = evalWord i t p * evalWord i t q := by
  have hs : ∀ y, t * i y = i (τ y) * t := fun y =>
    mul_inv_eq_iff_eq_mul.mp (hconj y)
  have htt : t * t = i c := by rw [← pow_two, hsq]
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  cases a <;> cases b
  · simp only [mk_ff, evalWord_false, map_mul]
  · simp only [mk_ft, evalWord_false, evalWord_true, map_mul, mul_assoc]
  · simp only [mk_tf, evalWord_false, evalWord_true, map_mul]
    rw [mul_assoc (i x) (i (τ y)) t, mul_assoc (i x) t (i y), hs y]
  · simp only [mk_tt, evalWord_false, evalWord_true, map_mul]
    calc
      i x * i (τ y) * i c = i x * i (τ y) * (t * t) := by rw [htt]
      _ = i x * (i (τ y) * t) * t := by simp only [mul_assoc]
      _ = i x * (t * i y) * t := by rw [hs y]
      _ = i x * t * (i y * t) := by simp only [mul_assoc]

/-- Liegt t nicht im Bild von H, so sind die Normalformen eindeutig. -/
theorem evalWord_injective {i : H →* G} {t : G} (hi : Function.Injective i)
    (ht : t ∉ i.range) :
    Function.Injective (evalWord i t : Model τ c hτ hc hcτ → G) := by
  have key : ∀ x y : H, i x = i y * t → False := by
    intro x y h
    apply ht
    refine MonoidHom.mem_range.mpr ⟨y⁻¹ * x, ?_⟩
    rw [map_mul, map_inv, h, inv_mul_cancel_left]
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  cases a <;> cases b <;> simp only [evalWord_false, evalWord_true] at h
  · rw [hi h]
  · exact (key x y h).elim
  · exact (key y x h.symm).elim
  · rw [hi (mul_right_cancel h)]

/-- Bei passender Ordnung trifft die Auswertung jedes Element genau einmal. -/
theorem evalWord_bijective [Finite G] {i : H →* G} {t : G}
    (hcard : Nat.card G = Nat.card H * 2) (hi : Function.Injective i)
    (ht : t ∉ i.range) :
    Function.Bijective (evalWord i t : Model τ c hτ hc hcτ → G) := by
  have hinj : Function.Injective (evalWord i t : Model τ c hτ hc hcτ → G) :=
    evalWord_injective hi ht
  have hfin : Finite (Model τ c hτ hc hcτ) := Finite.of_injective _ hinj
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Model τ c hτ hc hcτ)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card (α := Model τ c hτ hc hcτ),
    ← Nat.card_eq_fintype_card (α := G), card_model, hcard]

/-! ### Universelle Eigenschaft -/

section Universal

variable (hτ hc hcτ)

/-- Der durch i und t bestimmte Homomorphismus aus dem Modell. -/
def lift (i : H →* G) (t : G) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) : Model τ c hτ hc hcτ →* G where
  toFun := evalWord i t
  map_one' := evalWord_one i t
  map_mul' := evalWord_mul hsq hconj

theorem lift_apply (i : H →* G) (t : G) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) (p : Model τ c hτ hc hcτ) :
    lift hτ hc hcτ i t hsq hconj p = evalWord i t p := rfl

theorem lift_incl (i : H →* G) (t : G) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) (x : H) :
    lift hτ hc hcτ i t hsq hconj (incl hτ hc hcτ x) = i x := by
  rw [lift_apply, incl_apply, evalWord_false]

theorem lift_gen (i : H →* G) (t : G) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) :
    lift hτ hc hcτ i t hsq hconj (gen hτ hc hcτ) = t := by
  change evalWord i t (⟨1, true⟩ : Model τ c hτ hc hcτ) = t
  rw [evalWord_true, map_one, one_mul]

/-- Die Auswertung der Wörter als Gruppenisomorphismus. -/
noncomputable def modelEquiv [Finite G] (i : H →* G) (t : G)
    (hcard : Nat.card G = Nat.card H * 2) (hi : Function.Injective i)
    (ht : t ∉ i.range) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) : Model τ c hτ hc hcτ ≃* G :=
  MulEquiv.ofBijective (lift hτ hc hcτ i t hsq hconj)
    (evalWord_bijective hcard hi ht)

theorem modelEquiv_apply [Finite G] (i : H →* G) (t : G)
    (hcard : Nat.card G = Nat.card H * 2) (hi : Function.Injective i)
    (ht : t ∉ i.range) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) (p : Model τ c hτ hc hcτ) :
    modelEquiv hτ hc hcτ i t hcard hi ht hsq hconj p = evalWord i t p := rfl

/-- Der Isomorphismus ist mit der Einbettung von H verträglich. -/
theorem modelEquiv_incl [Finite G] (i : H →* G) (t : G)
    (hcard : Nat.card G = Nat.card H * 2) (hi : Function.Injective i)
    (ht : t ∉ i.range) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) (x : H) :
    modelEquiv hτ hc hcτ i t hcard hi ht hsq hconj (incl hτ hc hcτ x) = i x :=
  lift_incl hτ hc hcτ i t hsq hconj x

/-- Der Isomorphismus bildet y auf t ab. -/
theorem modelEquiv_gen [Finite G] (i : H →* G) (t : G)
    (hcard : Nat.card G = Nat.card H * 2) (hi : Function.Injective i)
    (ht : t ∉ i.range) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) :
    modelEquiv hτ hc hcτ i t hcard hi ht hsq hconj (gen hτ hc hcτ) = t :=
  lift_gen hτ hc hcτ i t hsq hconj

/-- Es gibt genau einen verträglichen Isomorphismus. -/
theorem existsUnique_modelEquiv [Finite G] (i : H →* G) (t : G)
    (hcard : Nat.card G = Nat.card H * 2) (hi : Function.Injective i)
    (ht : t ∉ i.range) (hsq : t ^ 2 = i c)
    (hconj : ∀ x, t * i x * t⁻¹ = i (τ x)) :
    ∃! e : Model τ c hτ hc hcτ ≃* G,
      (∀ x, e (incl hτ hc hcτ x) = i x) ∧ e (gen hτ hc hcτ) = t := by
  refine ⟨modelEquiv hτ hc hcτ i t hcard hi ht hsq hconj,
    ⟨modelEquiv_incl hτ hc hcτ i t hcard hi ht hsq hconj,
      modelEquiv_gen hτ hc hcτ i t hcard hi ht hsq hconj⟩, ?_⟩
  rintro e ⟨he, hg⟩
  have hhom : e.toMonoidHom = lift hτ hc hcτ i t hsq hconj := by
    apply hom_ext
    · intro x
      exact (he x).trans (lift_incl hτ hc hcτ i t hsq hconj x).symm
    · exact hg.trans (lift_gen hτ hc hcτ i t hsq hconj).symm
  apply MulEquiv.ext
  intro p
  have hp := DFunLike.congr_fun hhom p
  exact hp

include hτ hc hcτ in
/-- Zwei endliche Gruppen mit denselben Erweiterungsdaten sind isomorph,
verträglich mit den Einbettungen von H und den ausgezeichneten Elementen. -/
theorem exists_equiv_of_same_data {K : Type w} [Group K] [Finite G] [Finite K]
    (i : H →* G) (t : G) (j : H →* K) (s : K)
    (hcardG : Nat.card G = Nat.card H * 2) (hcardK : Nat.card K = Nat.card H * 2)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ht : t ∉ i.range) (hs : s ∉ j.range)
    (htsq : t ^ 2 = i c) (hssq : s ^ 2 = j c)
    (htconj : ∀ x, t * i x * t⁻¹ = i (τ x))
    (hsconj : ∀ x, s * j x * s⁻¹ = j (τ x)) :
    ∃ e : G ≃* K, (∀ x, e (i x) = j x) ∧ e t = s := by
  obtain ⟨e₁, ⟨h₁, g₁⟩, _⟩ :=
    existsUnique_modelEquiv hτ hc hcτ i t hcardG hi ht htsq htconj
  obtain ⟨e₂, ⟨h₂, g₂⟩, _⟩ :=
    existsUnique_modelEquiv hτ hc hcτ j s hcardK hj hs hssq hsconj
  refine ⟨e₁.symm.trans e₂, fun x => ?_, ?_⟩
  · rw [MulEquiv.trans_apply, ← h₁ x, MulEquiv.symm_apply_apply, h₂]
  · rw [MulEquiv.trans_apply, ← g₁, MulEquiv.symm_apply_apply, g₂]

end Universal

end Gruppen2048.DoubleCover
