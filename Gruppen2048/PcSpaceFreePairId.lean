module

public import Gruppen2048.PcSpaceAvoid
public import Gruppen2048.PcSpaceSmall
public import Mathlib.Data.Fintype.BigOperators

/-!
# Freie Paare zum trivialen Block

Gezählt werden die Paare `(x, y)` von Fixvektoren eines Basiswechsels `g`,
für die weder `x` noch `y` noch `x + y` im verbotenen Raum `K` liegt.
Ist `n` die Zahl aller Fixvektoren und `m` die Zahl der Fixvektoren in `K`,
so gibt es genau `(n - m) * (n - 2 * m)` solche Paare.

Zu festem `x` außerhalb von `K` sind für `y` zwei disjunkte Mengen verboten,
nämlich `y ∈ K` und `x + y ∈ K`. Die Verschiebung um `x` bildet sie
bijektiv aufeinander ab.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

/-! ## Allgemeine Zählregeln -/

/-- Gleichwertige Bedingungen haben gleich viele Lösungen. -/
theorem freePair_singles_congr {P Q : Vec d → Prop} (h : ∀ x, P x ↔ Q x) :
    singles P = singles Q :=
  congrArg singles (funext fun x => propext (h x))

open Classical in
/-- Die Zahl der Lösungen als Summe über die Indikatorfunktion. -/
theorem freePair_singles_sum (P : Vec d → Prop) :
    singles P = (∑ x : Vec d, if P x then 1 else 0 : ℕ) := by
  unfold singles
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Eine unerfüllbare Bedingung hat keine Lösungen. -/
theorem freePair_singles_eq_zero (P : Vec d → Prop) (h : ∀ x, ¬ P x) :
    singles P = 0 := by
  rw [freePair_singles_sum]
  exact Finset.sum_eq_zero (fun x _ => if_neg (h x))

/-- Zerlegung der Lösungen nach einer zweiten Bedingung. -/
theorem freePair_singles_split (P Q : Vec d → Prop) :
    singles P = singles (fun x => P x ∧ Q x) + singles (fun x => P x ∧ ¬ Q x) := by
  rw [freePair_singles_sum P, freePair_singles_sum (fun x => P x ∧ Q x),
    freePair_singles_sum (fun x => P x ∧ ¬ Q x), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

open Classical in
/-- Paare werden faserweise über der ersten Komponente gezählt. -/
theorem freePair_pairs_sum (P : Vec d → Vec d → Prop) :
    pairs P = ∑ x : Vec d, singles (P x) := by
  unfold pairs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _ => (freePair_singles_sum (P x)).symm)

/-- Haben alle Fasern über `Q` dieselbe Größe `c` und sind alle übrigen Fasern
leer, so ist die Zahl der Paare ein Produkt. -/
theorem freePair_pairs_of_const (P : Vec d → Vec d → Prop) (Q : Vec d → Prop) (c : ℕ)
    (hpos : ∀ x, Q x → singles (P x) = c)
    (hneg : ∀ x, ¬ Q x → ∀ y, ¬ P x y) :
    pairs P = singles Q * c := by
  rw [freePair_pairs_sum, freePair_singles_sum Q, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : Q x
  · rw [if_pos hx, one_mul]
    exact hpos x hx
  · rw [if_neg hx, zero_mul]
    exact freePair_singles_eq_zero _ (hneg x hx)

/-! ## Die Faser über einem festen Vektor -/

/-- Verschiebung um einen Fixvektor `x` erhält die Zahl der Fixvektoren in `K`. -/
theorem freePair_singles_translate (K : Plane d) (g : BasisChange d) {x : Vec d}
    (hg : g x = x) :
    singles (fun y => g y = y ∧ x + y ∈ K) = singles (fun y => g y = y ∧ y ∈ K) := by
  unfold singles
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addLeft x) ?_)
  intro y
  change (g y = y ∧ x + y ∈ K) ↔ (g (x + y) = x + y ∧ x + y ∈ K)
  have hadd : g (x + y) = g x + g y := map_add g x y
  constructor
  · rintro ⟨hy, hk⟩
    refine ⟨?_, hk⟩
    rw [hadd, hg, hy]
  · rintro ⟨hy, hk⟩
    refine ⟨?_, hk⟩
    rw [hadd, hg] at hy
    exact add_left_cancel hy

/-- Zu einem Fixvektor `x` außerhalb von `K` zerfallen die Fixvektoren in die
zulässigen und in zwei gleich große verbotene Mengen. -/
theorem freePair_fiber_card (K : Plane d) (g : BasisChange d) {x : Vec d}
    (hg : g x = x) (hx : x ∉ K) :
    singles (fun y => g y = y ∧ y ∉ K ∧ x + y ∉ K) +
        2 * singles (fun y => g y = y ∧ y ∈ K) =
      singles (fun y => g y = y) := by
  -- Zuerst wird nach `y ∈ K` zerlegt.
  have h₁ : singles (fun y => g y = y) =
      singles (fun y => g y = y ∧ y ∈ K) + singles (fun y => g y = y ∧ y ∉ K) :=
    freePair_singles_split (fun y => g y = y) (fun y => y ∈ K)
  -- Der Rest wird nach `x + y ∈ K` zerlegt.
  have h₂ : singles (fun y => g y = y ∧ y ∉ K) =
      singles (fun y => (g y = y ∧ y ∉ K) ∧ x + y ∈ K) +
        singles (fun y => (g y = y ∧ y ∉ K) ∧ x + y ∉ K) :=
    freePair_singles_split (fun y => g y = y ∧ y ∉ K) (fun y => x + y ∈ K)
  -- Die beiden verbotenen Mengen sind disjunkt, da `x` nicht in `K` liegt.
  have hdisj : ∀ y : Vec d, x + y ∈ K → y ∉ K := by
    intro y hxy hy
    have h := K.sub_mem hxy hy
    rw [add_sub_cancel_right] at h
    exact hx h
  have h₃ : singles (fun y => (g y = y ∧ y ∉ K) ∧ x + y ∈ K) =
      singles (fun y => g y = y ∧ x + y ∈ K) :=
    freePair_singles_congr (fun y =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hdisj y h.2⟩, h.2⟩⟩)
  have h₄ : singles (fun y => (g y = y ∧ y ∉ K) ∧ x + y ∉ K) =
      singles (fun y => g y = y ∧ y ∉ K ∧ x + y ∉ K) :=
    freePair_singles_congr (fun y =>
      ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩)
  have h₅ := freePair_singles_translate K g hg
  omega

/-! ## Die Zahl der freien Paare -/

/-- Zahl der Paare von Fixvektoren, deren Erzeugnis `K` nur in null trifft. -/
theorem free_pairs_id {d : ℕ} (K : Plane d) (g : BasisChange d) :
    pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x+y ∉ K) ∧ g x = x ∧ g y = y) =
      let n := singles (fun x => g x = x)
      let m := singles (fun x => g x = x ∧ x ∈ K)
      (n-m) * (n-2*m) := by
  have hmain : pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x+y ∉ K) ∧ g x = x ∧ g y = y) =
      singles (fun x => g x = x ∧ x ∉ K) *
        (singles (fun x => g x = x) - 2 * singles (fun x => g x = x ∧ x ∈ K)) := by
    refine freePair_pairs_of_const _ _ _ ?_ ?_
    · intro x hx
      have hf := freePair_fiber_card K g hx.1 hx.2
      have he : singles (fun y => (x ∉ K ∧ y ∉ K ∧ x+y ∉ K) ∧ g x = x ∧ g y = y) =
          singles (fun y => g y = y ∧ y ∉ K ∧ x + y ∉ K) :=
        freePair_singles_congr (fun y =>
          ⟨fun h => ⟨h.2.2, h.1.2.1, h.1.2.2⟩,
            fun h => ⟨⟨hx.2, h.2.1, h.2.2⟩, hx.1, h.1⟩⟩)
      have hc : singles (fun y => g y = y ∧ y ∉ K ∧ x + y ∉ K) =
          singles (fun x => g x = x) - 2 * singles (fun x => g x = x ∧ x ∈ K) := by
        omega
      exact he.trans hc
    · intro x hx y h
      exact hx ⟨h.2.1, h.1.1⟩
  -- Die Fixvektoren außerhalb von `K` bilden das Komplement.
  have hs : singles (fun x => g x = x) =
      singles (fun x => g x = x ∧ x ∈ K) + singles (fun x => g x = x ∧ x ∉ K) :=
    freePair_singles_split (fun x => g x = x) (fun x => x ∈ K)
  have hd : singles (fun x => g x = x ∧ x ∉ K) =
      singles (fun x => g x = x) - singles (fun x => g x = x ∧ x ∈ K) := by
    omega
  rw [hd] at hmain
  exact hmain

end Gruppen2048.Binary.Space
