module

public import Gruppen2048.PcInvariantGridAffine

/-!
# Schnelle Zählung der Lösungen von x^(2^k) = 1

Die Zerlegung nach den 16 Anfangswörtern ist eine Umordnung der
Wortnummern. Die affine Zählung ergibt daher exakt die schon als
Isomorphieinvariante bewiesene Anzahl.
-/

@[expose] public section

namespace Gruppen2048.PC.Grid

private theorem sum_blocks (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (16 * n), f i =
      ∑ u ∈ Finset.range 16, ∑ v ∈ Finset.range n, f (u + 16 * v) := by
  rw [Finset.sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ _ n, ih]
    simp only [Nat.add_comm (16 * n)]

theorem count_eq (g : Grid) {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) (hb : Bounded rs) (hlen : 4 ≤ rs.length)
    (hv : g.valid (rs.drop 4) = true) (hc : g.check rs = true) (k : ℕ) :
    g.count rs k = (Probe.killed k).count rs := by
  have h : Model g rs xs := ⟨hp, hb, hlen, hv, hc⟩
  rw [count, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Probe.count, countWords, countRange_sum, h.size, sum_blocks]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u < 16 := Finset.mem_range.mp hu
  rw [countRange_sum, List.length_drop]
  apply Finset.sum_congr rfl
  intro v hv'
  have hv'' : v < 2 ^ (rs.drop 4).length := by simpa using Finset.mem_range.mp hv'
  have hi : u + 16 * v < 2 ^ rs.length := by
    rw [h.size]
    omega
  simp only [Nat.zero_add]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [h.killed_iff k u hu', (Probe.killed k).test_iff hp hb _ hi, Probe.holds]
  rw [pt, pack_coord hv _ hv'', ← word_split xs 4 _ _ hu']
  rfl

end Gruppen2048.PC.Grid
