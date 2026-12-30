module

public import Gruppen2048.PcShape
public import Gruppen2048.Feasible

/-!
Brücke zwischen der Profilbedingung `HasShape` und dem isomorphieinvarianten
Profil der Gruppen der Ordnung 2048. Jede solche Gruppe erfüllt die Bedingung
für ihr eigenes Profil, und positive Profile sind durch die Bedingung eindeutig
bestimmt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die Restsumme ab `i` zerfällt in den Eintrag an der Stelle `i` und die nächste Restsumme. -/
theorem sum_drop_step (p : List ℕ) (i : ℕ) :
    (p.drop i).sum = p[i]?.getD 0 + (p.drop (i + 1)).sum := by
  induction p generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simpa only [List.drop_succ_cons, List.getElem?_cons_succ] using ih i

/-- Listen mit positiven Einträgen sind durch ihre sämtlichen Restsummen festgelegt. -/
theorem eq_of_sum_drop_eq : ∀ p q : List ℕ,
    (∀ x ∈ p, 0 < x) → (∀ x ∈ q, 0 < x) →
    (∀ i : ℕ, (p.drop i).sum = (q.drop i).sum) → p = q := by
  intro p
  induction p with
  | nil =>
    intro q _ h2 h
    cases q with
    | nil => rfl
    | cons y r =>
      -- Ein positiver erster Eintrag widerspricht der Gesamtsumme null.
      have hy : 0 < y := h2 y (by simp)
      have h0 := h 0
      simp only [List.drop_zero, List.sum_nil, List.sum_cons] at h0
      omega
  | cons x l ih =>
    intro q h1 h2 h
    cases q with
    | nil =>
      have hx : 0 < x := h1 x (by simp)
      have h0 := h 0
      simp only [List.drop_zero, List.sum_nil, List.sum_cons] at h0
      omega
    | cons y r =>
      -- Die Schwänze stimmen nach Induktion überein, die Köpfe wegen der Gesamtsumme.
      have ht : l = r := ih r
        (fun z hz => h1 z (List.mem_cons_of_mem x hz))
        (fun z hz => h2 z (List.mem_cons_of_mem y hz))
        (fun i => by simpa only [List.drop_succ_cons] using h (i + 1))
      subst ht
      have h0 := h 0
      simp only [List.drop_zero, List.sum_cons] at h0
      have hxy : x = y := by omega
      rw [hxy]

/-- Die Restsummen des Profils sind genau die Zweierlogarithmen der Reihenglieder. -/
theorem sum_drop_profile (t : T) (i : ℕ) :
    ((profile t).drop i).sum = Gruppen2048.weight t i := by
  induction i with
  | zero => rw [List.drop_zero, profile_sum, weight_start]
  | succ i ih =>
    have hs := sum_drop_step (profile t) i
    rw [profile_at_all, ih] at hs
    have hl : Gruppen2048.layer t i =
        Gruppen2048.weight t i - Gruppen2048.weight t (i + 1) := rfl
    have hm : Gruppen2048.weight t (i + 1) ≤ Gruppen2048.weight t i :=
      weight_antitone t (Nat.le_succ i)
    omega

/-- Jede Gruppe der Ordnung 2048 erfüllt die Bedingung für ihr eigenes Profil. -/
theorem actual_shape (a : Law 2048) : HasShape (Carrier a) (profile (isoType a)) := by
  intro i
  rw [order_series, sum_drop_profile]

/-- Ein Profil mit positiven Einträgen ist durch die Gruppe eindeutig bestimmt. -/
theorem shape_unique {G : Type} [Group G] {p q : List ℕ}
    (hp : HasShape G p) (hq : HasShape G q)
    (h1 : ∀ x ∈ p, 0 < x) (h2 : ∀ x ∈ q, 0 < x) : p = q := by
  apply eq_of_sum_drop_eq p q h1 h2
  intro i
  have h : 2 ^ (p.drop i).sum = 2 ^ (q.drop i).sum := (hp i).symm.trans (hq i)
  exact Nat.pow_right_injective (le_refl 2) h

/-- Für positive Listen ist die Bedingung gleichwertig zur Gleichheit mit dem Profil. -/
theorem shape_iff_profile (a : Law 2048) (p : List ℕ) (h : ∀ x ∈ p, 0 < x) :
    HasShape (Carrier a) p ↔ profile (isoType a) = p := by
  constructor
  · intro hp
    exact shape_unique (actual_shape a) hp (profile_positive (isoType a)) h
  · intro hp
    rw [← hp]
    exact actual_shape a

/-- Die Bedingung legt insbesondere die Gruppenordnung fest. -/
theorem shape_card {G : Type} [Group G] {p : List ℕ} (hp : HasShape G p) :
    Nat.card G = 2 ^ p.sum := by
  have h := hp 0
  rwa [series_zero, Subgroup.card_top, List.drop_zero] at h

/-- Die Bedingung überträgt sich entlang von Isomorphismen. -/
theorem shape_of_iso {G H : Type} [Group G] [Group H] (e : G ≃* H) {p : List ℕ}
    (hp : HasShape G p) : HasShape H p := by
  intro i
  rw [← series_iso e, Subgroup.card_map_of_injective e.injective]
  exact hp i

/-- Fassung für beliebige Gruppen, die zu einem Gesetz der Ordnung 2048 isomorph sind. -/
theorem shape_iff_profile_of_iso {G : Type} [Group G] (a : Law 2048)
    (e : G ≃* Carrier a) (p : List ℕ) (h : ∀ x ∈ p, 0 < x) :
    HasShape G p ↔ profile (isoType a) = p :=
  ⟨fun hp => (shape_iff_profile a p h).mp (shape_of_iso e hp),
    fun hp => shape_of_iso e.symm ((shape_iff_profile a p h).mpr hp)⟩

end Gruppen2048.PC
