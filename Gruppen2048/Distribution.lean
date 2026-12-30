module

public import Gruppen2048.Equations
public import Gruppen2048.Defect
public import Gruppen2048.HistData

/-!
Der Wert einer Burnside-Summe ergibt sich aus der Verteilung der
Kerndimensionen über alle Paare von Basiswechseln. Die folgenden Beweise
trennen die geprüfte Summation explizit von der offenen Rangrechnung.
-/

@[expose] public section

namespace Gruppen2048.Binary

abbrev Histogram := List (ℕ × ℕ)

noncomputable def nullity {d k : ℕ} (g : Changes d k) :=
  Module.finrank F (LinearMap.ker (constraintMap g.1 g.2))

abbrev Arithmetic (d k n : ℕ) (h : Histogram) : Prop :=
  (h.map Prod.fst).Nodup ∧ (h.map Prod.snd).sum = frames d d * frames k k ∧
  (h.map (fun p => p.2 * 2 ^ p.1)).sum = n * (frames d d * frames k k)

/-- Offene Häufigkeitsangaben. Vollständigkeit folgt aus der Gesamtsumme. -/
def Frequencies (d k : ℕ) (h : Histogram) : Prop :=
  ∀ p ∈ h, Nat.card {g : Changes d k // nullity g = p.1} = p.2

private theorem weighted_fibers {X : Type} [Fintype X] (g : X → ℕ) (f : ℕ → ℕ)
    (h : Histogram) (hn : (h.map Prod.fst).Nodup)
    (hc : (h.map Prod.snd).sum = Nat.card X)
    (hf : ∀ p ∈ h, Nat.card {x // g x = p.1} = p.2) :
    (∑ x, f (g x)) = (h.map (fun p => p.2 * f p.1)).sum := by
  classical
  let t := (h.map Prod.fst).toFinset
  let w (n : ℕ) := (Finset.univ.filter (fun x => g x = n)).card
  have hw (p : ℕ × ℕ) (hp : p ∈ h) : w p.1 = p.2 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hf p hp
  have hsum : (∑ n ∈ t, w n) = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, ← hc]
    unfold t
    rw [List.sum_toFinset w hn, List.map_map, List.map_congr_left (f := w ∘ Prod.fst)
      (g := Prod.snd) (l := h) hw]
  unfold w at hsum
  rw [Finset.sum_card_fiberwise_eq_card_filter, ← Finset.card_univ] at hsum
  have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hsum.ge
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => g x ∈ t), f (g x) := by rw [hall]
    _ = ∑ n ∈ t, w n * f n := by
      rw [← Finset.sum_fiberwise_eq_sum_filter']
      simp only [Finset.sum_const, smul_eq_mul, w]
    _ = _ := by
      unfold t
      rw [List.sum_toFinset _ hn, List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun p hp => congrArg (· * f p.1) (hw p hp)))

theorem count_from_distribution {d k n : ℕ} {h : Histogram}
    (ha : Arithmetic d k n h) (hf : Frequencies d k h) : Nat.card (AllTypes d k) = n := by
  classical
  let := bases d
  let := bases k
  apply all_types_of_mass
  have hc : (h.map Prod.snd).sum = Nat.card (Changes d k) := by
    rw [ha.2.1, Changes, Nat.card_prod, basis_count, basis_count]
  have hw := weighted_fibers (X := Changes d k) nullity (fun i => 2^i) h ha.1 hc hf
  have hm : mass d k = ∑ g : Changes d k, fixed g.1 g.2 :=
    (Fintype.sum_prod_type (fun g : Changes d k => fixed g.1 g.2)).symm
  rw [hm]
  simp only [fixed_eq_pow]
  exact hw.trans ha.2.2

theorem difference_formula {d k : ℕ} (h : d + (k+1) = 11) :
    profileCount [d,k+1] = Nat.card (AllTypes d (k+1)) - Nat.card (AllTypes d k) := by
  rw [class_two_formula h (Nat.succ_pos k), count_defect, Nat.add_sub_cancel]

end Gruppen2048.Binary
