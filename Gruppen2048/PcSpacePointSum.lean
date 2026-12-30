module

public import Gruppen2048.PcSpaceBad

/-!
# Summation über Punktbahnen

Ein echter Unterraum (er enthält K nicht) trifft K in höchstens einer
nichttrivialen Richtung. Daher kann er nicht zwei verschiedene Punktbahnen
aus K zugleich treffen. Die Anzahl der Bahnen von Unterräumen, die
irgendeinen Punkt einer Liste paarweise inäquivalenter Vertreter treffen,
ist somit die Summe der einzelnen Anzahlen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Ob ein Unterraum die Bahn von f trifft, hängt nur von seiner Klasse ab. -/
theorem meets_invariant {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (f : Vec d)
    (a : A) (U W : Plane d) (h : ∀ v, v ∈ U ↔ ρ a v ∈ W) :
    meets ρ f U ↔ meets ρ f W := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    change ρ (a * b) f ∈ W
    rw [map_mul, mul_apply_eq_comp]
    exact (h _).mp hb
  · rintro ⟨b, hb⟩
    refine ⟨a⁻¹ * b, ?_⟩
    change ρ (a⁻¹ * b) f ∈ U
    apply (h _).mpr
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    exact hb

/-- Eine unerfüllbare Bedingung liefert keine Bahnen. -/
private theorem number_eq_zero {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {P : Plane d → Prop} (h : ∀ U, ¬ P U) : number ρ P = 0 := by
  unfold number
  haveI : IsEmpty (Spaces ρ P) := ⟨fun x => by
    obtain ⟨U, _⟩ := Quotient.exists_rep x
    exact h U.val U.property⟩
  exact Nat.card_of_isEmpty

/-- Ein von null verschiedener Vektor bleibt unter der Wirkung ungleich null. -/
private theorem moved_ne_zero {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    (a : A) {f : Vec d} (h : f ≠ 0) : ρ a f ≠ 0 := by
  intro h0
  apply h
  apply (ρ a).injective
  rw [h0, map_zero]

/-- Trifft ein echter Unterraum die Bahnen zweier nichttrivialer Punkte
aus K, so liegen beide Punkte in derselben Bahn. -/
private theorem same_orbit_of_meets {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (hu : UniqueIntersection K) {k : ℕ}
    {U : Plane d} (hU : properRank k K U) {f g : Vec d}
    (hf : f ∈ K ∧ f ≠ 0) (hg : g ∈ K ∧ g ≠ 0)
    (mf : meets ρ f U) (mg : meets ρ g U) : ∃ c : A, ρ c f = g := by
  obtain ⟨a, ha⟩ := mf
  obtain ⟨b, hb⟩ := mg
  -- Beide verschobenen Punkte liegen im Schnitt von K und U.
  have e : ρ a f = ρ b g :=
    hu U hU.2 (ρ a f) ((hp a f).mp hf.1) ha (moved_ne_zero ρ a hf.2)
      (ρ b g) ((hp b g).mp hg.1) hb (moved_ne_zero ρ b hg.2)
  refine ⟨b⁻¹ * a, ?_⟩
  apply (ρ b).injective
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  exact e

/-- Für paarweise inäquivalente nichttriviale Punkte aus K ist die Anzahl
der Bahnen echter Unterräume, die einen der Punkte treffen, die Summe der
Anzahlen zu den einzelnen Punkten. -/
theorem number_meets {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (hu : UniqueIntersection K) (k : ℕ)
    (xs : List (Vec d)) (hx : ∀ f ∈ xs, f ∈ K ∧ f ≠ 0)
    (hn : xs.Pairwise (fun f g => ∀ a : A, ρ a f ≠ g)) :
    number ρ (fun U => properRank k K U ∧ meetsAny ρ xs U) =
      (xs.map (fun f => number ρ (fun U => properRank k K U ∧ meets ρ f U))).sum := by
  induction xs with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    apply number_eq_zero
    rintro U ⟨_, g, hg, _⟩
    cases hg
  | cons f xs ih =>
    have hc := List.pairwise_cons.mp hn
    have hf : f ∈ K ∧ f ≠ 0 := hx f (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ g ∈ xs, g ∈ K ∧ g ≠ 0 :=
      fun g hg => hx g (List.mem_cons.mpr (Or.inr hg))
    -- Zerlegung danach, ob die Bahn des ersten Punktes getroffen wird.
    have hs : number ρ (fun U => properRank k K U ∧ meetsAny ρ (f :: xs) U) =
        number ρ (fun U => (properRank k K U ∧ meetsAny ρ (f :: xs) U) ∧ meets ρ f U) +
          number ρ (fun U =>
            (properRank k K U ∧ meetsAny ρ (f :: xs) U) ∧ ¬ meets ρ f U) :=
      number_split ρ (fun U => properRank k K U ∧ meetsAny ρ (f :: xs) U)
        (fun U => meets ρ f U) (fun a U W h => meets_invariant ρ f a U W h)
    have p1 : ∀ U : Plane d,
        ((properRank k K U ∧ meetsAny ρ (f :: xs) U) ∧ meets ρ f U) ↔
          (properRank k K U ∧ meets ρ f U) := by
      intro U
      constructor
      · intro h
        exact ⟨h.1.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, ⟨f, ⟨List.mem_cons.mpr (Or.inl rfl), h.2⟩⟩⟩, h.2⟩
    have p2 : ∀ U : Plane d,
        ((properRank k K U ∧ meetsAny ρ (f :: xs) U) ∧ ¬ meets ρ f U) ↔
          (properRank k K U ∧ meetsAny ρ xs U) := by
      intro U
      constructor
      · rintro ⟨⟨hU, g, hg, hm⟩, hno⟩
        rcases List.mem_cons.mp hg with he | hg'
        · rw [he] at hm
          exact absurd hm hno
        · exact ⟨hU, ⟨g, ⟨hg', hm⟩⟩⟩
      · rintro ⟨hU, g, hg, hm⟩
        refine ⟨⟨hU, ⟨g, ⟨List.mem_cons.mpr (Or.inr hg), hm⟩⟩⟩, ?_⟩
        -- Zwei verschiedene Punktbahnen können nicht zugleich getroffen werden.
        intro hfU
        obtain ⟨c, e⟩ := same_orbit_of_meets ρ hp hu hU hf (ht g hg) hfU hm
        exact hc.1 g hg c e
    have h1 : number ρ (fun U =>
          (properRank k K U ∧ meetsAny ρ (f :: xs) U) ∧ meets ρ f U) =
        number ρ (fun U => properRank k K U ∧ meets ρ f U) := number_congr ρ p1
    have h2 : number ρ (fun U =>
          (properRank k K U ∧ meetsAny ρ (f :: xs) U) ∧ ¬ meets ρ f U) =
        number ρ (fun U => properRank k K U ∧ meetsAny ρ xs U) := number_congr ρ p2
    have h3 := ih ht hc.2
    rw [List.map_cons, List.sum_cons, hs, h1, h2, h3]

end Gruppen2048.Binary.Space
