module

public import Gruppen2048.Bits
public import Gruppen2048.KernTestData
public import Gruppen2048.Vertreter

/-! Die Zielkoordinaten einer quadratischen Abbildung liegen jeweils
m Bits auseinander. Die Verschiebungen der Zielmatrizen werden an
den ursprünglichen Matrixspalten geprüft. -/

@[expose] public section

namespace Gruppen2048.Binary

def spread (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => (if x.testBit 0 then 1 else 0) ^^^ (spread m k (x >>> 1) <<< m)

private theorem test_first (b : Bool) (i : ℕ) :
    (if b then (1 : ℕ) else 0).testBit i = (decide (i = 0) && b) := by
  cases b
  · simp
  · simp only [ite_true, Bool.and_true]
    exact (Nat.testBit_two_pow (n := 0)).trans (by simp [eq_comm])

theorem spread_bit {m k : ℕ} (x j z : ℕ) (hj : j < k) (hz : z < m) :
    (spread m k x).testBit (z+m*j) = (decide (z=0) && x.testBit j) := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    rw [spread, Nat.testBit_xor, test_first, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [not_le.mpr hz]
    | succ j =>
      have he : z + m * (j+1) = z + m*j + m := by rw [Nat.mul_succ, Nat.add_assoc]
      rw [he, Nat.add_sub_cancel, ih _ j (by omega), Nat.testBit_shiftRight]
      simp [show m ≠ 0 by omega, Nat.add_comm 1]

theorem map_bang {α β : Type} [Inhabited α] [Inhabited β] (f : α → β)
    {l : List α} {i : ℕ} (h : i < l.length) : (l.map f)[i]! = f l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem Encodes.spread_eq {k : ℕ} {a : BasisChange k} {cols : List ℕ}
    (h : Encodes a cols) (m : ℕ) (i j : Fin k) (z : Fin m) :
    unpack (k*m) (cols.map (spread m k))[i.val]! (finProdFinEquiv (j,z)) =
      if z.val = 0 then a (unit i) j else 0 := by
  rw [h.2.2 i, map_bang _ (h.1.symm ▸ i.isLt)]
  unfold unpack
  rw [finProdFinEquiv_apply_val, spread_bit _ _ _ j.isLt z.isLt]
  by_cases hz : z.val = 0 <;> simp [hz]

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem spread46 :
    matrices6.map (List.map (spread 10 6)) = shifts46 := by decide +kernel

theorem spread47 :
    matrices7.map (List.map (spread 10 7)) = shifts47 := by decide +kernel

theorem spread55 :
    matrices5.map (List.map (spread 15 5)) = shifts55 := by decide +kernel

theorem spread56 :
    matrices6.map (List.map (spread 15 6)) = shifts56 := by decide +kernel

theorem spread64 :
    matrices4.map (List.map (spread 21 4)) = shifts64 := by decide +kernel

theorem spread65 :
    matrices5.map (List.map (spread 21 5)) = shifts65 := by decide +kernel

theorem spread73 :
    matrices3.map (List.map (spread 28 3)) = shifts73 := by decide +kernel

theorem spread74 :
    matrices4.map (List.map (spread 28 4)) = shifts74 := by decide +kernel

theorem spread82 :
    matrices2.map (List.map (spread 36 2)) = shifts82 := by decide +kernel

theorem spread83 :
    matrices3.map (List.map (spread 36 3)) = shifts83 := by decide +kernel

theorem spread91 :
    matrices1.map (List.map (spread 45 1)) = shifts91 := by decide +kernel

theorem spread92 :
    matrices2.map (List.map (spread 45 2)) = shifts92 := by decide +kernel

end Gruppen2048.Binary
