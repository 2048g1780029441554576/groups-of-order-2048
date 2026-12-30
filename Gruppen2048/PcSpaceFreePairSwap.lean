module

public import Gruppen2048.PcSpaceFreePairId
public import Gruppen2048.PcSpacePair

/-!
# Freie Paare zum Vertauschungsblock

Gezählt werden die von einem Basiswechsel `g` vertauschten Paare `(x, y)`,
für die weder `x` noch `y` noch `x + y` im verbotenen Raum `K` liegt.
Dabei sei `K` unter `g` stabil.

Wegen `y = g x` ist ein solches Paar durch `x` bestimmt. Liegt `x + g x`
nicht in `K`, so liegen wegen der Stabilität auch `x` und `g x` nicht in `K`.
Von allen Lösungen von `g (g x) = x` sind daher genau diejenigen
mit `x + g x ∈ K` abzuziehen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-! ## Vertauschte Paare als einzelne Vektoren -/

/-- Vertauschte Paare mit einer beliebigen Zusatzbedingung `R` entsprechen
den Fixpunkten `x` von `g ^ 2`, für die `R x (g x)` gilt. -/
theorem freeSwap_pairs_graph {d : ℕ} (g : BasisChange d)
    (R : Vec d → Vec d → Prop) :
    pairs (fun x y => R x y ∧ g x = y ∧ g y = x) =
      singles (fun x => g (g x) = x ∧ R x (g x)) := by
  let e : {u : Vec d × Vec d // R u.1 u.2 ∧ g u.1 = u.2 ∧ g u.2 = u.1} ≃
      {x : Vec d // g (g x) = x ∧ R x (g x)} :=
    { toFun := fun u =>
        ⟨u.1.1, (congrArg (fun z : Vec d => g z) u.2.2.1).trans u.2.2.2, by
          have hxy : g u.1.1 = u.1.2 := u.2.2.1
          have hR : R u.1.1 u.1.2 := u.2.1
          rw [← hxy] at hR
          exact hR⟩
      invFun := fun x => ⟨(x.1, g x.1), x.2.2, rfl, x.2.1⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl u.2.2.1)
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- Die Fixpunkte von `g ^ 2` werden durch den Kern von `1 + X ^ 2` gezählt. -/
theorem freeSwap_singles {d : ℕ} (g : BasisChange d) :
    singles (fun x => g (g x) = x) = solutions g [true, false] := by
  rw [← pairs_swap g]
  have h := freeSwap_pairs_graph g (fun _ _ => True)
  simpa only [true_and, and_true] using h.symm

/-! ## Die Bedingung außerhalb des verbotenen Raums -/

/-- Ist `K` unter `g` stabil, so genügt es, dass `x + g x` außerhalb von `K`
liegt: Dann liegen auch `x` und `g x` außerhalb von `K`. -/
theorem freeSwap_outside {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) (x : Vec d) :
    (x ∉ K ∧ g x ∉ K ∧ x + g x ∉ K) ↔ x + g x ∉ K := by
  constructor
  · intro h
    exact h.2.2
  · intro h
    have hx : x ∉ K := fun hxK =>
      h (Submodule.add_mem K hxK ((hp x).mp hxK))
    exact ⟨hx, fun hy => hx ((hp x).mpr hy), h⟩

/-! ## Zählformeln -/

/-- Die freien vertauschten Paare entsprechen den Fixpunkten `x` von `g ^ 2`
mit `x + g x` außerhalb von `K`. -/
theorem freeSwap_pairs_eq_singles {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) =
      singles (fun x => g (g x) = x ∧ ¬ (x + g x ∈ K)) := by
  refine (freeSwap_pairs_graph g
    (fun x y => x ∉ K ∧ y ∉ K ∧ x + y ∉ K)).trans
      (freePair_singles_congr ?_)
  intro x
  exact and_congr_right (fun _ => freeSwap_outside K g hp x)

/-- Zerlegung aller Fixpunkte von `g ^ 2` danach, ob `x + g x` in `K` liegt. -/
theorem freeSwap_solutions_split {d : ℕ} (K : Plane d) (g : BasisChange d) :
    solutions g [true, false] =
      singles (fun x => g (g x) = x ∧ x + g x ∈ K) +
        singles (fun x => g (g x) = x ∧ ¬ (x + g x ∈ K)) :=
  (freeSwap_singles g).symm.trans
    (freePair_singles_split (fun x : Vec d => g (g x) = x)
      (fun x : Vec d => x + g x ∈ K))

/-- Die Zahl der freien vertauschten Paare: Von allen vertauschten Paaren
werden diejenigen abgezogen, deren Summe in `K` liegt. -/
theorem free_pairs_swap {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    pairs (fun x y => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ g x = y ∧ g y = x) =
      solutions g [true, false] -
        singles (fun x => g (g x) = x ∧ x + g x ∈ K) := by
  rw [freeSwap_pairs_eq_singles K g hp, freeSwap_solutions_split K g]
  omega

end Gruppen2048.Binary.Space
