module

public import Gruppen2048.CubicMoves
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Zählen über Fasern

Allgemeine Zählaussagen für endliche Typen: Die Kardinalität eines endlichen
Typs ist die Summe der Kardinalitäten der Fasern einer Abbildung. Die zweite
Fassung summiert über ein Repräsentantensystem der Zielmenge.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

/-- Die Kardinalität eines endlichen Typs ist die Summe der Faserkardinalitäten
einer beliebigen Abbildung in einen endlichen Indextyp. -/
theorem card_total_fibers {T I : Type} [Finite T] [Fintype I] (p : T → I) :
    Nat.card T = ∑ i : I, Nat.card {x : T // p x = i} := by
  -- Jede Faser ist als Teiltyp eines endlichen Typs endlich.
  let : ∀ i : I, Fintype {x : T // p x = i} := fun _ => Fintype.ofFinite _
  calc
    Nat.card T = Nat.card (Σ i : I, {x : T // p x = i}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv p).symm
    _ = Fintype.card (Σ i : I, {x : T // p x = i}) :=
      Nat.card_eq_fintype_card
    _ = ∑ i : I, Fintype.card {x : T // p x = i} := by
      rw [Fintype.card_sigma]
    _ = ∑ i : I, Nat.card {x : T // p x = i} :=
      Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm

/-- Faserzählung über Repräsentanten: Parametrisiert `r` den Indextyp bijektiv
und hat die Faser über `r j` genau `n j` Elemente, so ist die Gesamtzahl die
Summe der `n j`. -/
theorem card_total_reps {T I J : Type} [Finite T] [Fintype J]
    (p : T → I) (r : J → I) (hr : Function.Bijective r) (n : J → ℕ)
    (hn : ∀ j, Nat.card {x : T // p x = r j} = n j) :
    Nat.card T = ∑ j : J, n j := by
  -- Die Endlichkeit von `I` wird entlang der Bijektion von `J` übertragen.
  let : Fintype I := Fintype.ofEquiv J (Equiv.ofBijective r hr)
  calc
    Nat.card T = ∑ i : I, Nat.card {x : T // p x = i} :=
      card_total_fibers p
    _ = ∑ j : J, Nat.card {x : T // p x = r j} :=
      (Equiv.sum_comp (Equiv.ofBijective r hr)
        (fun i : I => Nat.card {x : T // p x = i})).symm
    _ = ∑ j : J, n j :=
      Finset.sum_congr rfl fun j _ => hn j

end Gruppen2048.Binary.Third
