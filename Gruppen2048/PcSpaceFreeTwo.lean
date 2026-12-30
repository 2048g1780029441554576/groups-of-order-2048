module

public import Gruppen2048.PcSpaceFreePairTerms
public import Gruppen2048.PcSpaceFreePairSwap
public import Gruppen2048.PcSpaceFreePairCycle
public import Gruppen2048.PcSpaceFreeConj
public import Gruppen2048.PcSpaceValues

/-!
# Die freie innere Summe in Dimension zwei

Die Summe über alle Basiswechsel der Dimension zwei wird mit den drei
Klassenvertretern (Identität, Vertauschung, Dreierzyklus) und den
Klassengrößen 1, 3 und 2 ausgewertet.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Auswertung der freien inneren Summe für `k = 2` durch Lösungszahlen von `g`
und durch Anzahlen einzelner Vektoren mit Bedingungen an `K`. -/
theorem freeInner_two {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeInner K g 2 =
      let n := solutions g [true]
      let m := singles (fun x => g x = x ∧ x ∈ K)
      (n-m) * (n-2*m) +
        3 * (solutions g [true,false] - singles (fun x => g (g x) = x ∧ x + g x ∈ K)) +
        2 * (solutions g [true,true] - singles (fun x => g (g x) = x + g x ∧ x ∈ K)) := by
  -- Beitrag der Identität
  have h1 : freeTerm K g (decode 2 [1,2]) =
      (solutions g [true] - singles (fun x => g x = x ∧ x ∈ K)) *
        (solutions g [true] - 2 * singles (fun x => g x = x ∧ x ∈ K)) := by
    rw [← singles_id g]
    exact (freeTerm_pair_id K g).trans (free_pairs_id K g)
  -- Beitrag der Vertauschung
  have h2 : freeTerm K g (decode 2 [2,1]) =
      solutions g [true,false] -
        singles (fun x => g (g x) = x ∧ x + g x ∈ K) :=
    (freeTerm_pair_swap K g).trans (free_pairs_swap K g hp)
  -- Beitrag des Dreierzyklus
  have h3 : freeTerm K g (decode 2 [2,3]) =
      solutions g [true,true] -
        singles (fun x => g (g x) = x + g x ∧ x ∈ K) :=
    (freeTerm_pair_cycle K g).trans (free_pairs_cycle K g hp)
  -- Gewichtete Summe über die drei Klassenvertreter
  rw [freeInner_reps K g reps2]
  simp only [representatives, matrices2, weights2, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    h1, h2, h3]
  -- Es bleibt nur die Umklammerung der Summe.
  exact (Nat.add_assoc _ _ _).symm

end Gruppen2048.Binary.Space
