module

public import Gruppen2048.CubicWideCheck
public import Gruppen2048.CubicWideCoordinates

/-! Connect the packed subtotals to the mathematical parent sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

variable {r n : ℕ} {I : Type} {s : Family (r+n) 2}
  {a : I → First r} {q : I → First 2} {ms : List ℕ}

structure Suite (s : Family (r+n) 2) (a : I → First r) (q : I → First 2) (ms : List ℕ) where
  R : Shared s
  D : BlockData s (coords r n) a
  dim : Module.finrank F (solveSpace s) = 3
  moves : ∀ i (P : First (r+n)), (∀ x, (coords r n (P x)).1 = a i (coords r n x).1) →
    (∀ x, R.l (P x) = R.l x) ∧ (∀ x, R.w (P x) = q i (R.w x))
  inputs : ∃ (hp : GoodPlaces (r+n) 21 places6) (rs ss : List ℕ) (bs : List (List ℕ)),
    SolveRows hp s rs ∧ SolutionColumns (model R) ss bs ∧
    motions (r+n) 2 3 21 places6 rs ss bs = ms

namespace Suite

variable (T : Suite s a q ms)

theorem term (i : I) (c : First n) {as cs zs : List ℕ} (ha : Encodes (a i) as)
    (hc : Encodes c cs) (Z : First 3) (he : Encodes Z zs)
    (hz : ∀ v w, Z (product (q i v) (q i w)) = product v w) (b : ℕ) :
    parentScore 3 (T.D.element i c (lowerOf r n b)) = value r n 21 places6 ms as cs zs b := by
  obtain ⟨hl,hw⟩ := T.moves i (block (coords r n) (a i) c (lowerOf r n b))
    (fun x => congrArg Prod.fst (block_apply _ _ _ _ x))
  obtain ⟨hp,rs,ss,bs,hr,hs,hm⟩ := T.inputs
  have hh := parentScore_eq T.R T.dim (T.D.element i c (lowerOf r n b)) (q i) Z hl hw hz
    hp hr hs (columns_ok ha hc b) he
  rw [systemWords,hm] at hh
  exact hh

theorem entry (i : I) {as zs : List ℕ} (ha : Encodes (a i) as)
    (Z : First 3) (he : Encodes Z zs)
    (hz : ∀ v w, Z (product (q i v) (q i w)) = product v w) (x : Entry)
    (hv : x.valid r n as) (hx : x.checked r n ms as zs) :
    x.w * T.D.lowerSum 3 i (decode n x.cs) = x.result r n := by
  have hc := decode_encodes hv.1
  rw [T.D.lowerSum_words 3 i _ ha hc x.ws hv.2,Entry.result,weight,← (show
    subtotal r n 21 places6 ms as x.cs zs x.ws = x.total from hx),subtotal]
  have hw (z : ℕ) := T.term i _ ha hc Z he hz (applyBits x.ws z)
  simp only [hw]
  rfl

theorem row_sum (i : I) {as zs : List ℕ} (ha : Encodes (a i) as)
    (Z : First 3) (he : Encodes Z zs)
    (hz : ∀ v w, Z (product (q i v) (q i w)) = product v w)
    {xs : List Entry} (hv : ∀ x ∈ xs, x.valid r n as)
    (hx : ∀ x ∈ xs, x.checked r n ms as zs)
    {cs : List (List ℕ)} {ws : List ℕ} (hk : xs.map Entry.key = cs.zip ws) :
    ((representatives n cs ws).map (fun p => p.2 * T.D.lowerSum 3 i p.1)).sum =
      (xs.map (Entry.result r n)).sum := by
  rw [representatives,← hk,List.map_map,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun x h => T.entry i ha Z he hz x (hv x h) (hx x h)

variable [Fintype I]

def result (r n : ℕ) (rows : I → List Entry) :=
  (∑ i, ((rows i).map (Entry.result r n)).sum) / (Fintype.card I * (frames n n * 2^(r*n)))

include T in
theorem complete {cs : List (List ℕ)} {ws : List ℕ}
    (hc : ClassList (representatives n cs ws)) (rows : I → List Entry)
    (hr : ∀ i, ((representatives n cs ws).map (fun p => p.2 * T.D.lowerSum 3 i p.1)).sum =
      ((rows i).map (Entry.result r n)).sum) :
    parentTotal s 3 = result r n rows := by
  rw [parentTotal,T.D.parentMass_eq 3 hc,T.D.parent_card_eq,result]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => hr i)

#print axioms complete
#print axioms row_sum

end Suite

end Gruppen2048.Binary.Third.Wide.Three
