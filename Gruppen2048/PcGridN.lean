module

public import Gruppen2048.PcGridNCenter

/-!
# Auswertung von Isomorphieinvarianten in affinen Koordinaten

Die Zerlegung nach den d Anfangsbits ordnet die Wortnummern um.
Sowohl Potenz- als auch Zentralitätsbedingungen und beliebige logische
Kombinationen stehen über den Konstruktoren von `Probe` zur Verfügung.
-/

@[expose] public section

namespace Gruppen2048.PC.GridN

open Grid

private theorem sum_blocks (f : ℕ → ℕ) (m n : ℕ) :
    ∑ i ∈ Finset.range (m * n), f i =
      ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range n, f (u + m * v) := by
  rw [Finset.sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ _ n, ih]
    simp only [Nat.add_comm (m * n)]

theorem count_eq (d : ℕ) (g : Grid) {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) (hb : Bounded rs) (hlen : d ≤ rs.length)
    (hv : g.valid (rs.drop d) = true) (hc : GridN.check d g rs = true) (p : Probe) :
    GridN.count d g rs p = p.count rs := by
  have h : Model d g rs xs := ⟨hp, hb, hlen, hv, hc⟩
  rw [GridN.count, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Probe.count, countWords, countRange_sum, h.size, sum_blocks]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' := Finset.mem_range.mp hu
  rw [countRange_sum, List.length_drop]
  apply Finset.sum_congr rfl
  intro v hv'
  have hv'' : v < 2 ^ (rs.drop d).length := by simpa using Finset.mem_range.mp hv'
  simp only [Nat.zero_add]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [h.test_iff p u hu', p.test_iff hp hb _ (h.index_lt hu' hv'')]
  rw [pt, pack_coord hv _ hv'', ← word_split xs d _ _ hu']

end Gruppen2048.PC.GridN
