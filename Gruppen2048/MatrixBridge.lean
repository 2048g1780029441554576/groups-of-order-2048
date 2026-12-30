module

public import Gruppen2048.ProbeBits
public import Gruppen2048.PairWeights
public import Gruppen2048.Monomials
public import Gruppen2048.KernBridge

/-!
Der zentrale Übergang von den in Bits gespeicherten Listen zur exakten
Bahnenzahl. Jede Zeile der numerischen Matrix wird als Liste der
Kerndimensionen der tatsächlich wirkenden Basiswechsel identifiziert.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d k m : ℕ} {ps : Places} {u v : List ℕ}
    {xs ys ss ts ns : List (List ℕ)}

private theorem drop_weights {xs : List (BasisChange d × ℕ)} {ys : List (BasisChange k × ℕ)} :
    nullityMatrix xs ys =
    (xs.map Prod.fst).map (fun b => (ys.map Prod.fst).map (fun a => nullity (b,a))) := by
  simp only [nullityMatrix, List.map_map, Function.comp_def]

theorem realize_matrices
    (hl : xs.length = u.length) (hr : ys.length = v.length)
    (hx : ClassList (representatives d xs u)) (hy : ClassList (representatives k ys v))
    (gx : ∀ x ∈ xs, GoodMatrix d x) (gy : ∀ y ∈ ys, GoodMatrix k y)
    (hp : GoodPlaces d m ps)
    (es : xs.map (substitute d ps) = ss) (et : ys.map (List.map (spread m k)) = ts)
    (bs : ∀ s ∈ ss, s.length = m ∧ ∀ x ∈ s, x < 2 ^ m)
    (bt : ∀ t ∈ ts, t.length = k ∧ ∀ x ∈ t, x < 2 ^ (m*(k-1)+1))
    (rows : ss.map (kernelRow m ts) = ns) : Realizes d k u v ns := by
  refine ⟨_,_,hx,hy,representatives_weights d hl,representatives_weights k hr,?_⟩
  rw [drop_weights, representatives_values d hl, representatives_values k hr, ← rows]
  subst ss ts
  simp only [List.map_map, Function.comp_def, kernelRow]
  apply List.map_congr_left
  intro x hx'
  have hb := decode_encodes (gx x hx')
  have hs := bs _ (List.mem_map_of_mem hx')
  apply List.map_congr_left
  intro y hy'
  have ha := decode_encodes (gy y hy')
  have ht := bt _ (List.mem_map_of_mem hy')
  rw [ht.1]
  exact (system_nullity _ _ (placesEquiv hp) _ _ hs.1 ht.1 hs.2 ht.2
    (substitute_eq hp hb) (ha.spread_eq m)).symm

end Gruppen2048.Binary
