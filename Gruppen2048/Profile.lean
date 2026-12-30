module

public import Gruppen2048.Types
public import Gruppen2048.Series
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Index

/-!
Für Gruppen der Ordnung 2¹¹ liefern die Ordnungen der Glieder der
unteren Exponent-2-Reihe ein isomorphieinvariantes Profil.
-/
@[expose] public section

namespace Gruppen2048
noncomputable section

abbrev T := Types 2048

theorem order_law (a : Law 2048) : Nat.card (Carrier a) = 2 ^ 11 := by
  rw [card_carrier]
  decide

/-- Der Zweierlogarithmus der Ordnung des i-ten Gliedes der Reihe. -/
def weight (t : T) (i : ℕ) : ℕ :=
  Quotient.lift (fun a : Law 2048 => Nat.log 2 (Nat.card (series (Carrier a) i)))
    (by
      intro a b h
      obtain ⟨e⟩ := (show Nonempty (Carrier a ≃* Carrier b) from h)
      rw [← series_iso e, Subgroup.card_map_of_injective e.injective]) t

theorem weight_mk (a : Law 2048) (i : ℕ) :
    weight (isoType a) i = Nat.log 2 (Nat.card (series (Carrier a) i)) := rfl

theorem order_series (a : Law 2048) (i : ℕ) :
    Nat.card (series (Carrier a) i) = 2 ^ weight (isoType a) i := by
  have hd := (series (Carrier a) i).card_subgroup_dvd_card
  rw [order_law] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [weight_mk, hk, Nat.log_pow (by decide : 1 < 2)]

theorem weight_zero_iff (a : Law 2048) (i : ℕ) :
    weight (isoType a) i = 0 ↔ series (Carrier a) i = ⊥ := by
  constructor
  · intro h
    apply Subgroup.eq_bot_of_card_eq
    rw [order_series, h, pow_zero]
  · intro h
    rw [weight_mk, h, Subgroup.card_bot]
    decide

@[simp] theorem weight_start (t : T) : weight t 0 = 11 := by
  induction t using Quotient.inductionOn with
  | _ a => rw [show Quotient.mk _ a = isoType a from rfl, weight_mk, series_zero,
      Subgroup.card_top, order_law, Nat.log_pow (by decide : 1 < 2)]

@[simp] theorem weight_end (t : T) : weight t 11 = 0 := by
  induction t using Quotient.inductionOn with
  | _ a => exact (weight_zero_iff a 11).mpr (series_end (order_law a))

theorem weight_antitone (t : T) : Antitone (weight t) := by
  induction t using Quotient.inductionOn with
  | _ a =>
    intro i j hij
    exact Nat.log_mono_right (Subgroup.card_le_of_le
      (series_antitone (G := Carrier a) hij))

theorem exists_end (t : T) : ∃ i, weight t i = 0 := ⟨11, weight_end t⟩

/-- Der erste triviale Schritt ist die Exponent-2-Klasse. -/
def height (t : T) := Nat.find (exists_end t)

theorem weight_height (t : T) : weight t (height t) = 0 := Nat.find_spec (exists_end t)

theorem height_le_iff (t : T) (i : ℕ) : height t ≤ i ↔ weight t i = 0 := by
  constructor
  · intro hi
    exact Nat.eq_zero_of_le_zero ((weight_antitone t hi).trans_eq (weight_height t))
  · exact Nat.find_min' (exists_end t)

theorem height_mk_le (a : Law 2048) (i : ℕ) :
    height (isoType a) ≤ i ↔ series (Carrier a) i = ⊥ :=
  (height_le_iff _ _).trans (weight_zero_iff a i)

theorem height_pos (t : T) : 0 < height t := by
  rw [← not_le, height_le_iff, weight_start]
  decide

theorem height_le (t : T) : height t ≤ 11 := (height_le_iff t _).mpr (weight_end t)

theorem weight_strict (t : T) (i : ℕ) (hi : i < height t) :
    weight t (i+1) < weight t i := by
  induction t using Quotient.inductionOn with
  | _ a =>
    have hne := mt (height_mk_le a i).mpr (not_le.mpr hi)
    have hlt := Subgroup.card_lt_of_lt (series_strict (order_law a) hne)
    rw [order_series, order_series a i] at hlt
    exact Nat.lt_of_not_ge (fun h => (not_le.mpr hlt) (Nat.pow_le_pow_right (by decide) h))

theorem remaining_le (t : T) (i j : ℕ) (h : i + j ≤ height t) : j ≤ weight t i := by
  induction j generalizing i with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h₁ := weight_strict t i (by omega)
    have h₂ := ih (i + 1) (by omega)
    omega

def layer (t : T) (i : ℕ) := weight t i - weight t (i+1)

/-- Der Eintrag ist der Zweierlogarithmus des Index [Pᵢ : Pᵢ₊₁]. -/
theorem layer_order (a : Law 2048) (i : ℕ) :
    Nat.card (series (Carrier a) (i+1)) * 2 ^ layer (isoType a) i =
      Nat.card (series (Carrier a) i) := by
  rw [order_series, order_series a i, ← pow_add, layer,
    Nat.add_sub_of_le (weight_antitone _ (Nat.le_succ i))]

def profile (t : T) : List ℕ := (List.range (height t)).map (layer t)

@[simp] theorem profile_length (t : T) : (profile t).length = height t := by
  simp [profile]

theorem profile_positive (t : T) : ∀ x ∈ profile t, 0 < x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact Nat.sub_pos_of_lt (weight_strict t i (List.mem_range.mp hi))

theorem profile_sum (t : T) : (profile t).sum = 11 := by
  have aux (n : ℕ) : ((List.range n).map (layer t)).sum + weight t n = 11 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.add_assoc, layer,
        Nat.sub_add_cancel (weight_antitone _ (Nat.le_succ n))]
      exact ih
  simpa only [profile, weight_height, Nat.add_zero] using aux (height t)

end
end Gruppen2048
