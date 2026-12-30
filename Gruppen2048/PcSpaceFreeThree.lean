module

public import Gruppen2048.PcSpaceFreeTripleTerms
public import Gruppen2048.PcSpaceFreeTripleId
public import Gruppen2048.PcSpaceFreeTripleCycle
public import Gruppen2048.PcSpaceFreeTripleSwap
public import Gruppen2048.PcSpaceFreeCompanion

/-! Die sechs Konjugationsklassen von GL(3,2) liefern die Zahl der
äquivarianten Tripel, die modulo K linear unabhängig bleiben. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

theorem freeInner_three {d : ℕ} (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeInner K g 3 =
      let a := solutions g [true]
      let b := singles (fun x => g x = x ∧ x ∈ K)
      let c := solutions g [true,true] - singles (fun x => g (g x) = x + g x ∧ x ∈ K)
      let s := solutions g [true,false] - singles (fun x => g (g x) = x ∧ x + g x ∈ K)
      let u := solutions g [true,true,true] -
        singles (fun x => g (g (g x)) = x + g x + g (g x) ∧ x + g (g x) ∈ K)
      let v := solutions g [true,true,false] -
        singles (fun x => g (g (g x)) = x + g x ∧ x ∈ K)
      let w := solutions g [true,false,true] -
        singles (fun x => g (g (g x)) = x + g (g x) ∧ x ∈ K)
      (a-b) * (a-2*b) * (a-4*b) + (56 * ((a-b) * c) +
        (21 * (s * (a-2*b)) + (42 * u + (24 * v + 24 * w)))) := by
  rw [freeInner_reps K g reps3]
  simp only [representatives, matrices3, weights3, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    freeTerm_triple_id, freeTerm_triple_cycle, freeTerm_triple_swap, freeTerm_triple_seven,
    freeTerm_triple_three, freeTerm_triple_five, free_triples_id, free_triples_cycle K g hp,
    free_triples_swap K g hp, free_triples_seven K g hp, free_triples_three K g hp,
    free_triples_five K g hp, singles_id]

end Gruppen2048.Binary.Space
