module

public import Gruppen2048.PcSpaceFreePairId
public import Gruppen2048.PcSpacePair

/-!
# Freie Paare zum zyklischen Block

Gezählt werden die Paare `(x, y)` mit `g x = y` und `g y = x + y`, für die
weder `x` noch `y` noch `x + y` im verbotenen Raum `K` liegt. Dabei ist `K`
unter dem Basiswechsel `g` stabil.

Die erste Komponente bestimmt das Paar. Liegt `x` außerhalb von `K`, so gilt
dies wegen der Stabilität auch für `g x` und für `g (g x) = x + g x`. Also
bleibt nur die Bedingung `x ∉ K` übrig, und die gesuchte Zahl ist die Differenz
aus der Zahl aller Lösungen und der Zahl der Lösungen in `K`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-! ## Allgemeine Zählregeln für Paare -/

/-- Gleichwertige Bedingungen werden von gleich vielen Paaren erfüllt. -/
theorem freeCycle_pairs_congr {d : ℕ} {P Q : Vec d → Vec d → Prop}
    (h : ∀ x y, P x y ↔ Q x y) : pairs P = pairs Q :=
  congrArg pairs (funext fun x => funext fun y => propext (h x y))

/-- Paare auf dem Graphen einer Abbildung `f` werden durch ihre erste
Komponente gezählt. -/
theorem freeCycle_pairs_graph {d : ℕ} (f : Vec d → Vec d)
    (R : Vec d → Vec d → Prop) :
    pairs (fun x y => f x = y ∧ R x y) = singles (fun x => R x (f x)) := by
  let e : {u : Vec d × Vec d // f u.1 = u.2 ∧ R u.1 u.2} ≃
      {x : Vec d // R x (f x)} :=
    { toFun := fun u => ⟨u.1.1, (congrArg (R u.1.1) u.2.1).mpr u.2.2⟩
      invFun := fun x => ⟨(x.1, f x.1), rfl, x.2⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl u.2.1)
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-! ## Die zyklische Rekursion -/

/-- Die Lösungen der Rekursion `g (g x) = x + g x` werden durch den Kern von
`1 + X + X ^ 2` gezählt. -/
theorem freeCycle_singles_total {d : ℕ} (g : BasisChange d) :
    singles (fun x => g (g x) = x + g x) = solutions g [true, true] := by
  have h : pairs (fun x y => g x = y ∧ g y = x + y) =
      singles (fun x => g (g x) = x + g x) :=
    freeCycle_pairs_graph (fun x => g x) (fun x y => g y = x + y)
  exact h.symm.trans (pairs_cycle g)

/-- Ist `K` unter `g` stabil und liegt `x` außerhalb von `K`, so liegt auch
`g x` außerhalb von `K`. -/
theorem freeCycle_image_not_mem {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) {x : Vec d} (hx : x ∉ K) :
    g x ∉ K :=
  fun h => hx ((hp x).mpr h)

/-- Erfüllt `x` außerhalb von `K` die zyklische Rekursion, so liegt auch
`x + g x` außerhalb von `K`. -/
theorem freeCycle_sum_not_mem {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) {x : Vec d}
    (hc : g (g x) = x + g x) (hx : x ∉ K) : x + g x ∉ K := by
  have h : g (g x) ∉ K :=
    freeCycle_image_not_mem K g hp (freeCycle_image_not_mem K g hp hx)
  rw [hc] at h
  exact h

/-- Freie zyklische Paare entsprechen den Lösungen der Rekursion außerhalb
von `K`. -/
theorem freeCycle_pairs_eq_singles {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x + y) =
      singles (fun x => g (g x) = x + g x ∧ ¬ x ∈ K) := by
  -- Zuerst wird die Graphenbedingung nach vorn gezogen.
  have h₁ : pairs (fun x y =>
        (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x + y) =
      pairs (fun x y =>
        g x = y ∧ ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g y = x + y)) :=
    freeCycle_pairs_congr (fun _ _ =>
      ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩)
  -- Danach bestimmt die erste Komponente das ganze Paar.
  have h₂ : pairs (fun x y =>
        g x = y ∧ ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g y = x + y)) =
      singles (fun x =>
        (x ∉ K ∧ g x ∉ K ∧ x + g x ∉ K) ∧ g (g x) = x + g x) :=
    freeCycle_pairs_graph (fun x => g x)
      (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g y = x + y)
  -- Wegen der Stabilität genügt die Bedingung an die erste Komponente.
  have h₃ : singles (fun x =>
        (x ∉ K ∧ g x ∉ K ∧ x + g x ∉ K) ∧ g (g x) = x + g x) =
      singles (fun x => g (g x) = x + g x ∧ ¬ x ∈ K) :=
    freePair_singles_congr (fun _ =>
      ⟨fun h => ⟨h.2, h.1.1⟩,
        fun h => ⟨⟨h.2, freeCycle_image_not_mem K g hp h.2,
          freeCycle_sum_not_mem K g hp h.1 h.2⟩, h.1⟩⟩)
  exact h₁.trans (h₂.trans h₃)

/-! ## Zählformel -/

/-- Die Zahl der freien zyklischen Paare ist die Zahl aller Lösungen der
Rekursion, vermindert um die Zahl der Lösungen in `K`. -/
theorem free_pairs_cycle {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x + y) =
      solutions g [true, true] -
        singles (fun x => g (g x) = x + g x ∧ x ∈ K) := by
  have hs : singles (fun x => g (g x) = x + g x) =
      singles (fun x => g (g x) = x + g x ∧ x ∈ K) +
        singles (fun x => g (g x) = x + g x ∧ ¬ x ∈ K) :=
    freePair_singles_split (fun x => g (g x) = x + g x) (fun x => x ∈ K)
  have ht : solutions g [true, true] =
      singles (fun x => g (g x) = x + g x ∧ x ∈ K) +
        singles (fun x => g (g x) = x + g x ∧ ¬ x ∈ K) :=
    (freeCycle_singles_total g).symm.trans hs
  rw [freeCycle_pairs_eq_singles K g hp, ht]
  exact (Nat.add_sub_cancel_left _ _).symm

end Gruppen2048.Binary.Space
