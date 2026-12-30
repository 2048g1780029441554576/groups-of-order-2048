module

public import Gruppen2048.PcSpaceDefs

/-!
# Zerlegung der Bahnenzahl von Unterräumen

Eine unter der Wirkung invariante Eigenschaft zerlegt die Menge der Bahnen
in zwei disjunkte Teile. Da der Rang invariant ist, lässt sich die Anzahl der
Bahnen mit beschränktem Rang schrittweise nach dem genauen Rang aufteilen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Ein endlicher Binärraum besitzt nur endlich viele Unterräume. -/
instance finite_plane (d : ℕ) : Finite (Plane d) :=
  Finite.of_injective (fun (U : Plane d) (v : Vec d) => v ∈ U) (by
    intro U W h
    exact Submodule.ext fun v => iff_of_eq (congrFun h v))

/-- Auch die Menge der Bahnen ist endlich. -/
instance finite_spaces {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (P : Plane d → Prop) : Finite (Spaces ρ P) :=
  Finite.of_surjective (Quotient.mk (imageRel ρ P)) Quotient.exists_rep

/-- Zwei Unterräume haben genau dann dieselbe Klasse, wenn ein Gruppenelement
den einen auf den anderen abbildet. -/
theorem space_eq_iff {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (P : Plane d → Prop) (U W : {U : Plane d // P U}) :
    Quotient.mk (imageRel ρ P) U = Quotient.mk (imageRel ρ P) W ↔
      ∃ a : A, ∀ v, v ∈ U.val ↔ ρ a v ∈ W.val :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Gleichwertige Bedingungen liefern dieselbe Bahnenzahl. -/
theorem number_congr {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {P R : Plane d → Prop} (h : ∀ U, P U ↔ R U) : number ρ P = number ρ R := by
  have e : P = R := funext fun U => propext (h U)
  rw [e]

/-- Eine stärkere Bedingung R führt zu einer Abbildung in die Bahnen zu P. -/
def incl {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {P R : Plane d → Prop} (h : ∀ U, R U → P U) : Spaces ρ R → Spaces ρ P :=
  Quotient.lift
    (fun U : {U : Plane d // R U} =>
      Quotient.mk (imageRel ρ P) ⟨U.val, h U.val U.property⟩)
    (by
      intro U W hr
      have hs : ∃ a : A, ∀ v, v ∈ U.val ↔ ρ a v ∈ W.val := hr
      exact (space_eq_iff ρ P ⟨U.val, h U.val U.property⟩
        ⟨W.val, h W.val W.property⟩).mpr hs)

/-- Beim Abschwächen der Bedingung fallen keine Bahnen zusammen. -/
theorem incl_injective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {P R : Plane d → Prop} (h : ∀ U, R U → P U) :
    Function.Injective (incl ρ h) := by
  intro x y e
  obtain ⟨U, rfl⟩ := Quotient.exists_rep x
  obtain ⟨W, rfl⟩ := Quotient.exists_rep y
  exact (space_eq_iff ρ R U W).mpr
    ((space_eq_iff ρ P ⟨U.val, h U.val U.property⟩
      ⟨W.val, h W.val W.property⟩).mp e)

/-- Zusammenfügen der Bahnen mit Q und der Bahnen ohne Q. -/
def splitMap {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (P Q : Plane d → Prop) :
    Spaces ρ (fun U => P U ∧ Q U) ⊕ Spaces ρ (fun U => P U ∧ ¬ Q U) → Spaces ρ P :=
  Sum.elim
    (incl (P := P) (R := fun U => P U ∧ Q U) ρ (fun _ h => h.1))
    (incl (P := P) (R := fun U => P U ∧ ¬ Q U) ρ (fun _ h => h.1))

/-- Für invariantes Q ist das Zusammenfügen injektiv. -/
theorem splitMap_injective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (P Q : Plane d → Prop)
    (hi : ∀ (a : A) (U W : Plane d), (∀ v, v ∈ U ↔ ρ a v ∈ W) → (Q U ↔ Q W)) :
    Function.Injective (splitMap ρ P Q) := by
  intro x y e
  rcases x with x | x
  · rcases y with y | y
    · have e' : incl (P := P) (R := fun U => P U ∧ Q U) ρ (fun _ h => h.1) x =
          incl (P := P) (R := fun U => P U ∧ Q U) ρ (fun _ h => h.1) y := e
      exact congrArg Sum.inl (incl_injective ρ _ e')
    · -- Eine Bahn mit Q kann keine Bahn ohne Q treffen.
      obtain ⟨U, rfl⟩ := Quotient.exists_rep x
      obtain ⟨W, rfl⟩ := Quotient.exists_rep y
      obtain ⟨a, ha⟩ := (space_eq_iff ρ P ⟨U.val, U.property.1⟩
        ⟨W.val, W.property.1⟩).mp e
      exact absurd ((hi a U.val W.val ha).mp U.property.2) W.property.2
  · rcases y with y | y
    · obtain ⟨U, rfl⟩ := Quotient.exists_rep x
      obtain ⟨W, rfl⟩ := Quotient.exists_rep y
      obtain ⟨a, ha⟩ := (space_eq_iff ρ P ⟨U.val, U.property.1⟩
        ⟨W.val, W.property.1⟩).mp e
      exact absurd ((hi a U.val W.val ha).mpr W.property.2) U.property.2
    · have e' : incl (P := P) (R := fun U => P U ∧ ¬ Q U) ρ (fun _ h => h.1) x =
          incl (P := P) (R := fun U => P U ∧ ¬ Q U) ρ (fun _ h => h.1) y := e
      exact congrArg Sum.inr (incl_injective ρ _ e')

/-- Jede Bahn liegt in einem der beiden Teile. -/
theorem splitMap_surjective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (P Q : Plane d → Prop) : Function.Surjective (splitMap ρ P Q) := by
  intro y
  obtain ⟨U, rfl⟩ := Quotient.exists_rep y
  by_cases hq : Q U.val
  · exact ⟨Sum.inl (Quotient.mk (imageRel ρ (fun X => P X ∧ Q X))
      ⟨U.val, ⟨U.property, hq⟩⟩), rfl⟩
  · exact ⟨Sum.inr (Quotient.mk (imageRel ρ (fun X => P X ∧ ¬ Q X))
      ⟨U.val, ⟨U.property, hq⟩⟩), rfl⟩

/-- Die Bahnen zerfallen in die Bahnen mit Q und die Bahnen ohne Q. -/
noncomputable def partitionEquiv {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (P Q : Plane d → Prop)
    (hi : ∀ (a : A) (U W : Plane d), (∀ v, v ∈ U ↔ ρ a v ∈ W) → (Q U ↔ Q W)) :
    (Spaces ρ (fun U => P U ∧ Q U) ⊕ Spaces ρ (fun U => P U ∧ ¬ Q U)) ≃ Spaces ρ P :=
  Equiv.ofBijective (splitMap ρ P Q)
    ⟨splitMap_injective ρ P Q hi, splitMap_surjective ρ P Q⟩

/-- Zerlegung der Bahnenzahl nach einer invarianten Eigenschaft. -/
theorem number_split {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (P Q : Plane d → Prop)
    (hi : ∀ (a : A) (U W : Plane d), (∀ v, v ∈ U ↔ ρ a v ∈ W) → (Q U ↔ Q W)) :
    number ρ P = number ρ (fun U => P U ∧ Q U) + number ρ (fun U => P U ∧ ¬ Q U) := by
  unfold number
  rw [← Nat.card_sum]
  exact (Nat.card_congr (partitionEquiv ρ P Q hi)).symm

/-- Ein Basiswechsel, der U auf W abbildet, liefert einen linearen
Isomorphismus der beiden Unterräume. -/
noncomputable def planeEquiv {d : ℕ} (b : BasisChange d) {U W : Plane d}
    (h : ∀ v, v ∈ U ↔ b v ∈ W) : U ≃ₗ[F] W where
  toFun x := ⟨b x.val, (h x.val).mp x.property⟩
  invFun y := ⟨b.symm y.val, (h (b.symm y.val)).mpr (by
    rw [b.apply_symm_apply]
    exact y.property)⟩
  map_add' x y := Subtype.ext (map_add b x.val y.val)
  map_smul' c x := Subtype.ext (map_smul b c x.val)
  left_inv x := Subtype.ext (b.symm_apply_apply x.val)
  right_inv y := Subtype.ext (b.apply_symm_apply y.val)

/-- Der Rang eines Unterraums ist unter Basiswechseln invariant. -/
theorem rankOf_eq {d : ℕ} (b : BasisChange d) {U W : Plane d}
    (h : ∀ v, v ∈ U ↔ b v ∈ W) : rankOf U = rankOf W :=
  (planeEquiv b h).finrank_eq

/-- Abspalten der Bahnen vom größten zugelassenen Rang. -/
theorem number_succ {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    number ρ (fun U => rankOf U ≤ k+1) =
      number ρ (fun U => rankOf U ≤ k) + number ρ (fun U => rankOf U = k+1) := by
  have h : number ρ (fun U => rankOf U ≤ k+1) =
      number ρ (fun U => rankOf U ≤ k+1 ∧ rankOf U ≤ k) +
        number ρ (fun U => rankOf U ≤ k+1 ∧ ¬ rankOf U ≤ k) :=
    number_split ρ (fun U => rankOf U ≤ k+1) (fun U => rankOf U ≤ k) (by
      intro a U W hr
      have e : rankOf U = rankOf W := rankOf_eq (ρ a) hr
      change rankOf U ≤ k ↔ rankOf W ≤ k
      rw [e])
  have p1 : ∀ U : Plane d, (rankOf U ≤ k+1 ∧ rankOf U ≤ k) ↔ rankOf U ≤ k := by
    intro U
    constructor <;> intro hU <;> omega
  have p2 : ∀ U : Plane d, (rankOf U ≤ k+1 ∧ ¬ rankOf U ≤ k) ↔ rankOf U = k+1 := by
    intro U
    constructor <;> intro hU <;> omega
  have h1 : number ρ (fun U => rankOf U ≤ k+1 ∧ rankOf U ≤ k) =
      number ρ (fun U => rankOf U ≤ k) := number_congr ρ p1
  have h2 : number ρ (fun U => rankOf U ≤ k+1 ∧ ¬ rankOf U ≤ k) =
      number ρ (fun U => rankOf U = k+1) := number_congr ρ p2
  rw [h, h1, h2]

/-- Die Bahnen vom Rang höchstens k, summiert nach dem genauen Rang. -/
theorem number_sum {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    number ρ (fun U => rankOf U ≤ k) =
      ∑ i ∈ Finset.range (k+1), number ρ (fun U => rankOf U = i) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
    exact number_congr ρ (fun U => Nat.le_zero)
  | succ k ih =>
    rw [Finset.sum_range_succ, number_succ ρ k, ih]

end Gruppen2048.Binary.Space
