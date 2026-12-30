module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Untere Exponent-2-Reihe

Die Indizierung beginnt mit der ganzen Gruppe bei 0. Der Übergang
von Pᵢ zu Pᵢ₊₁ verwendet die Quadrate in Pᵢ und die Kommutatoren
mit der ganzen Gruppe. Für die Längenschranke teilen wir in jedem
Induktionsschritt eine zentrale Untergruppe der Ordnung 2 heraus.
-/

@[expose] public section

namespace Gruppen2048

/-- Die untere Exponent-2-Reihe mit P₀ = G. -/
def series (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | i + 1 => Subgroup.closure ((fun x : G ↦ x ^ 2) '' (series G i : Set G)) ⊔
      ⁅series G i, (⊤ : Subgroup G)⁆

variable {G H : Type*} [Group G] [Group H]

@[simp] theorem series_zero : series G 0 = ⊤ := rfl

theorem series_succ (i : ℕ) :
    series G (i + 1) = Subgroup.closure ((fun x : G ↦ x ^ 2) '' (series G i : Set G)) ⊔
      ⁅series G i, (⊤ : Subgroup G)⁆ := rfl

/-- Surjektive Homomorphismen bilden jedes Glied auf das entsprechende
Glied der Zielgruppe ab. Dies gilt insbesondere für Quotienten. -/
theorem series_map (f : G →* H) (hf : Function.Surjective f) (i : ℕ) :
    (series G i).map f = series H i := by
  induction i with
  | zero => exact Subgroup.map_top_of_surjective f hf
  | succ i ih =>
    rw [series_succ, series_succ, Subgroup.map_sup, MonoidHom.map_closure,
      Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf, ← ih,
      Subgroup.coe_map, Set.image_image, Set.image_image]
    simp only [map_pow]

theorem series_iso (e : G ≃* H) (i : ℕ) :
    (series G i).map e.toMonoidHom = series H i :=
  series_map e.toMonoidHom e.surjective i

instance series_characteristic (i : ℕ) : (series G i).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun e ↦ series_iso e i

theorem series_antitone : Antitone (series G) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [series_succ]
  refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le_left _ _)
  rintro _ ⟨x, hx, rfl⟩
  exact (series G i).pow_mem hx 2

theorem series_stays {i j : ℕ} (h : i ≤ j) (hi : series G i = ⊥) : series G j = ⊥ :=
  eq_bot_iff.mpr ((series_antitone h).trans hi.le)

/-- Jede 2ⁱ-te Potenz gehört zum i-ten Glied. -/
theorem pow_mem_series (x : G) (i : ℕ) : x ^ (2 ^ i : ℕ) ∈ series G i := by
  induction i with
  | zero => exact Subgroup.mem_top _
  | succ i ih =>
    rw [series_succ, pow_succ, pow_mul]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨_, ih, rfl⟩)

open scoped commutatorElement in
/-- Bereits die Quadrate erzeugen P₁, weil jeder Kommutator ein Produkt
von drei Quadraten ist. -/
theorem series_one_eq : series G 1 = Subgroup.closure {y : G | ∃ x : G, y = x ^ 2} := by
  let K := Subgroup.closure {y : G | ∃ x : G, y = x ^ 2}
  have hs (x : G) : x ^ 2 ∈ K := Subgroup.subset_closure ⟨x, rfl⟩
  apply le_antisymm
  · rw [series_succ 0]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr ?_)
    · rintro _ ⟨x, _, rfl⟩
      exact hs x
    · intro x _ y _
      have h : ⁅x, y⁆ = x ^ 2 * (x⁻¹ * y) ^ 2 * (y⁻¹) ^ 2 := by
        simp [commutatorElement_def, sq, mul_assoc]
      rw [h]
      exact K.mul_mem (K.mul_mem (hs x) (hs _)) (hs _)
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    simpa using pow_mem_series x 1

/-- Das nächste Glied ist genau dann trivial, wenn das aktuelle Glied
zentral ist und jedes seiner Elemente Quadrat 1 hat. -/
theorem series_succ_eq_bot_iff (i : ℕ) :
    series G (i + 1) = ⊥ ↔ (∀ x ∈ series G i, x ^ 2 = 1) ∧ series G i ≤ Subgroup.center G := by
  rw [series_succ, sup_eq_bot_iff, Subgroup.closure_eq_bot_iff,
    Subgroup.commutator_top_right_eq_bot_iff_le_center]
  constructor
  · exact fun ⟨h, hc⟩ ↦ ⟨fun x hx ↦ h ⟨x, hx, rfl⟩, hc⟩
  · rintro ⟨h, hc⟩
    refine ⟨?_, hc⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

theorem series_one_iff : series G 1 = ⊥ ↔ ∀ x : G, x ^ 2 = 1 := by
  rw [series_one_eq, Subgroup.closure_eq_bot_iff]
  constructor
  · exact fun h x ↦ h ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact h x

/-- Cauchys Satz liefert ein Element der Ordnung 2 im Zentrum. -/
private theorem exists_central_two {n : ℕ} [Finite G] (hG : Nat.card G = 2 ^ (n + 1)) :
    ∃ N : Subgroup G, N ≤ Subgroup.center G ∧ Nat.card N = 2 := by
  obtain ⟨k, hk, hZ⟩ := IsPGroup.card_center_eq_prime_pow hG (Nat.succ_pos n)
  have hd : 2 ∣ Nat.card (Subgroup.center G) := by
    rw [hZ]
    exact dvd_pow_self 2 hk.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  refine ⟨Subgroup.zpowers (x : G), Subgroup.zpowers_le.mpr x.property, ?_⟩
  rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]

/-- Bei Ordnung 2ⁿ ist spätestens Pₙ trivial. -/
theorem series_end {n : ℕ} [Finite G] (hG : Nat.card G = 2 ^ n) : series G n = ⊥ := by
  induction n generalizing G with
  | zero =>
    rw [pow_zero] at hG
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
    exact eq_bot_iff.mpr fun x _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim x 1)
  | succ n ih =>
    obtain ⟨N, hcentral, hN⟩ := exists_central_two hG
    have : N.Normal := Subgroup.normal_of_le_center hcentral
    have hQ : Nat.card (G ⧸ N) = 2 ^ n := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1)
      rw [← pow_succ, ← hG, N.card_eq_card_quotient_mul_card_subgroup, hN]
    have hs : series G n ≤ N := by
      have hm := (series_map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) n).trans (ih hQ)
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hm
    refine (series_succ_eq_bot_iff n).mpr ⟨?_, hs.trans hcentral⟩
    intro x hx
    rw [← hN]
    exact orderOf_dvd_iff_pow_eq_one.mp (N.orderOf_dvd_natCard (hs hx))

/-- Vor dem trivialen Glied ist jeder Abstieg echt. Ein Gleichstand
würde alle folgenden Glieder konstant machen. -/
theorem series_strict {n i : ℕ} [Finite G] (hG : Nat.card G = 2 ^ n) (hi : series G i ≠ ⊥) :
    series G (i + 1) < series G i := by
  apply lt_of_le_of_ne (series_antitone (Nat.le_succ i))
  intro heq
  have hconst (k : ℕ) : series G (i + k) = series G i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, series_succ, ih, ← series_succ, heq]
  exact hi ((hconst n).symm.trans (series_stays (Nat.le_add_left n i) (series_end hG)))

end Gruppen2048
