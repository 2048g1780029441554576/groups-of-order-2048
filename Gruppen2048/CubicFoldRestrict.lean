module

public import Gruppen2048.CubicFoldCoeff

/-!
# Einschränkungen einer Trägerebene auf Erzeugern

Der Ausdruck `productCol p.1 m - p.2 • productCol m m` ist linear in `p`.
Über dem Körper mit zwei Elementen ist er auch linear in `m`: Die gemischten
Terme des Quadrats treten doppelt auf und heben sich weg, und jeder Skalar
stimmt mit seinem Quadrat überein. Daher genügt es, `p` und `m` jeweils
durch ein Erzeugendensystem laufen zu lassen.

Vorausgesetzt wird, dass `Plane.planeRestrictions` über `CubicFoldCoeff`
mittelbar importiert ist. Andernfalls ist das Modul mit dieser Definition
oben zusätzlich zu importieren.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

/-! ### Rechnen in Charakteristik zwei -/

/-- Jeder Skalar ist gleich seinem Quadrat. -/
theorem scalar_mul_self : ∀ c : F, c * c = c := by
  decide

/-- Die Verdopplung verschwindet in jedem Vektorraum über `F`. -/
theorem vector_add_self {V : Type*} [AddCommGroup V] [Module F V] (a : V) :
    a + a = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  calc
    a + a = (1 : F) • a + (1 : F) • a := by rw [one_smul]
    _ = ((1 : F) + 1) • a := (add_smul _ _ _).symm
    _ = 0 := by rw [h, zero_smul]

/-- Ein doppelt auftretender mittlerer Summand entfällt. -/
theorem vector_add_cancel_middle {V : Type*} [AddCommGroup V] [Module F V]
    (a b c : V) : (a + b) + (b + c) = a + c := by
  rw [add_assoc, ← add_assoc b b c, vector_add_self b, zero_add]

/-! ### Das Quadrat einer Linearform -/

/-- Das Quadrat ist additiv, da sich die gemischten Terme wegheben. -/
theorem productCol_sq_add (m n : Covec d) :
    productCol (m + n) (m + n) = productCol m m + productCol n n := by
  rw [productCol_add, productCol_add_right m m n, productCol_add_right n m n,
    productCol_symm n m]
  exact vector_add_cancel_middle _ _ _

/-- Das Quadrat ist homogen, da jeder Skalar gleich seinem Quadrat ist. -/
theorem productCol_sq_smul (c : F) (m : Covec d) :
    productCol (c • m) (c • m) = c • productCol m m := by
  rw [productCol_smul, productCol_smul_right, smul_smul, scalar_mul_self]

/-! ### Linearität der Einschränkungsspalten -/

/-- Additivität im Trägerelement. -/
theorem restrictCol_add_left (p q : Target d) (m : Covec d) :
    productCol (p + q).1 m - (p + q).2 • productCol m m =
      (productCol p.1 m - p.2 • productCol m m) +
        (productCol q.1 m - q.2 • productCol m m) := by
  change productCol (p.1 + q.1) m - (p.2 + q.2) • productCol m m = _
  rw [productCol_add, add_smul]
  exact add_sub_add_comm _ _ _ _

/-- Homogenität im Trägerelement. -/
theorem restrictCol_smul_left (c : F) (p : Target d) (m : Covec d) :
    productCol (c • p).1 m - (c • p).2 • productCol m m =
      c • (productCol p.1 m - p.2 • productCol m m) := by
  change productCol (c • p.1) m - (c * p.2) • productCol m m = _
  rw [productCol_smul, mul_smul, smul_sub]

/-- Additivität in der Linearform. -/
theorem restrictCol_add_right (p : Target d) (m n : Covec d) :
    productCol p.1 (m + n) - p.2 • productCol (m + n) (m + n) =
      (productCol p.1 m - p.2 • productCol m m) +
        (productCol p.1 n - p.2 • productCol n n) := by
  rw [productCol_sq_add, productCol_add_right, smul_add]
  exact add_sub_add_comm _ _ _ _

/-- Homogenität in der Linearform. -/
theorem restrictCol_smul_right (p : Target d) (c : F) (m : Covec d) :
    productCol p.1 (c • m) - p.2 • productCol (c • m) (c • m) =
      c • (productCol p.1 m - p.2 • productCol m m) := by
  rw [productCol_sq_smul, productCol_smul_right, smul_sub, smul_comm p.2 c]

/-- Die Einschränkungsspalten als bilineare Abbildung. -/
def restrictCol : Target d →ₗ[F] Covec d →ₗ[F] Coeffs d where
  toFun p :=
    { toFun := fun m => productCol p.1 m - p.2 • productCol m m
      map_add' := fun m n => restrictCol_add_right p m n
      map_smul' := fun c m => restrictCol_smul_right p c m }
  map_add' := by
    intro p q
    apply LinearMap.ext
    intro m
    exact restrictCol_add_left p q m
  map_smul' := by
    intro c p
    apply LinearMap.ext
    intro m
    exact restrictCol_smul_left c p m

theorem restrictCol_apply (p : Target d) (m : Covec d) :
    restrictCol p m = productCol p.1 m - p.2 • productCol m m := rfl

/-! ### Reduktion auf Erzeuger -/

section Generators

variable {ι κ : Type*}

/-- Enthält ein Unterraum die Einschränkungsspalten aller Paare von
Erzeugern, so enthält er sie für alle Elemente der erzeugten Räume. -/
theorem restrictCol_mem (B : ι → Target d) (M : κ → Covec d)
    (W : Submodule F (Coeffs d))
    (h : ∀ i k, restrictCol (B i) (M k) ∈ W)
    {p : Target d} (hp : p ∈ Submodule.span F (Set.range B))
    {m : Covec d} (hm : m ∈ Submodule.span F (Set.range M)) :
    restrictCol p m ∈ W := by
  -- Zuerst wird die Linearform bei festem Erzeuger `B i` verallgemeinert.
  have h1 : ∀ i, restrictCol (B i) m ∈ W := by
    intro i
    have hle : Submodule.span F (Set.range M) ≤
        Submodule.comap (restrictCol (B i)) W := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change restrictCol (B i) (M k) ∈ W
      exact h i k
    exact hle hm
  -- Danach wird das Trägerelement bei fester Linearform verallgemeinert.
  have hle : Submodule.span F (Set.range B) ≤
      Submodule.comap (LinearMap.flip restrictCol m) W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change restrictCol (B i) m ∈ W
    exact h1 i
  exact hle hp

/-- Der von den Einschränkungsspalten erzeugte Raum wird bereits von den
Spalten zu Erzeugern des Trägers und Erzeugern der Linearformen erzeugt. -/
theorem restrictSpan_family (B : ι → Target d) (M : κ → Covec d)
    (hM : Submodule.span F (Set.range M) = ⊤) :
    Submodule.span F
        {a : Coeffs d | ∃ p ∈ Submodule.span F (Set.range B), ∃ m : Covec d,
          productCol p.1 m - p.2 • productCol m m = a} =
      Submodule.span F
        {a : Coeffs d | ∃ i : ι, ∃ k : κ,
          productCol (B i).1 (M k) -
            (B i).2 • productCol (M k) (M k) = a} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, m, rfl⟩
    have hm : m ∈ Submodule.span F (Set.range M) := by
      rw [hM]
      exact Submodule.mem_top
    have h := restrictCol_mem B M
      (Submodule.span F
        {a : Coeffs d | ∃ i : ι, ∃ k : κ,
          productCol (B i).1 (M k) -
            (B i).2 • productCol (M k) (M k) = a})
      (fun i k => Submodule.subset_span ⟨i, k, rfl⟩) hp hm
    exact h
  · rw [Submodule.span_le]
    rintro _ ⟨i, k, rfl⟩
    exact Submodule.subset_span
      ⟨B i, Submodule.subset_span (Set.mem_range_self i), M k, rfl⟩

/-- Die Familie aller Linearformen erzeugt den ganzen Raum. -/
theorem span_all_covec :
    Submodule.span F (Set.range (fun m : Covec d => m)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro m
  exact Submodule.subset_span ⟨m, rfl⟩

/-! ### Die Einschränkungen einer Trägerebene -/

/-- Für die Einschränkungen genügen die Erzeuger `B i` des Trägers,
zunächst zusammen mit allen Linearformen `m`. -/
theorem planeRestrictions_span (P : First d) (B : ι → Target d) :
    Plane.planeRestrictions P (Submodule.span F (Set.range B)) =
      LinearMap.range
          ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔
        Submodule.span F
          {a : Coeffs d | ∃ i : ι, ∃ m : Covec d,
            productCol (B i).1 m - (B i).2 • productCol m m = a} :=
  congrArg
    (fun W : Submodule F (Coeffs d) =>
      LinearMap.range
          ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔ W)
    (restrictSpan_family B (fun m : Covec d => m) span_all_covec)

/-- Für die Einschränkungen genügen die Erzeuger `B i` des Trägers zusammen
mit einem beliebigen Erzeugendensystem `M` der Linearformen. -/
theorem planeRestrictions_span_family (P : First d) (B : ι → Target d)
    (M : κ → Covec d) (hM : Submodule.span F (Set.range M) = ⊤) :
    Plane.planeRestrictions P (Submodule.span F (Set.range B)) =
      LinearMap.range
          ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔
        Submodule.span F
          {a : Coeffs d | ∃ i : ι, ∃ k : κ,
            productCol (B i).1 (M k) -
              (B i).2 • productCol (M k) (M k) = a} :=
  congrArg
    (fun W : Submodule F (Coeffs d) =>
      LinearMap.range
          ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔ W)
    (restrictSpan_family B M hM)

/-- Dieselbe Aussage für einen Träger `L`, der als Erzeugnis gegeben ist. -/
theorem planeRestrictions_of_eq_span (P : First d)
    {L : Submodule F (Target d)} (B : ι → Target d)
    (hL : L = Submodule.span F (Set.range B))
    (M : κ → Covec d) (hM : Submodule.span F (Set.range M) = ⊤) :
    Plane.planeRestrictions P L =
      LinearMap.range
          ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔
        Submodule.span F
          {a : Coeffs d | ∃ i : ι, ∃ k : κ,
            productCol (B i).1 (M k) -
              (B i).2 • productCol (M k) (M k) = a} := by
  rw [hL]
  exact planeRestrictions_span_family P B M hM

/-- Ob die Einschränkungen in einem Unterraum liegen, wird auf den
Verschiebungen und den Paaren von Erzeugern geprüft. -/
theorem planeRestrictions_le_iff (P : First d) (B : ι → Target d)
    (M : κ → Covec d) (hM : Submodule.span F (Set.range M) = ⊤)
    (W : Submodule F (Coeffs d)) :
    Plane.planeRestrictions P (Submodule.span F (Set.range B)) ≤ W ↔
      LinearMap.range
          ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ≤ W ∧
        ∀ (i : ι) (k : κ),
          productCol (B i).1 (M k) -
            (B i).2 • productCol (M k) (M k) ∈ W := by
  rw [planeRestrictions_span_family P B M hM, sup_le_iff, Submodule.span_le]
  constructor
  · rintro ⟨hm, hs⟩
    exact ⟨hm, fun i k => hs ⟨i, k, rfl⟩⟩
  · rintro ⟨hm, hs⟩
    refine ⟨hm, ?_⟩
    rintro _ ⟨i, k, rfl⟩
    exact hs i k

end Generators

end Gruppen2048.Binary.Third.Pairing.Fold
