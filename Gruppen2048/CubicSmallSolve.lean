module

public import Gruppen2048.CubicSmallStep

/-! Simultaneous computation of 2^(number of columns - rank). -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

open BitRank Pairing.Fold.Peel

private theorem lengthInduction {α : Type} {motive : List α → Prop} (xs : List α)
    (ind : ∀ xs, (∀ ys : List α, ys.length < xs.length → motive ys) → motive xs) : motive xs :=
  (measure (List.length (α := α))).wf.induction xs ind

theorem rank_le_length (xs : List ℕ) : bitRank xs ≤ xs.length := by
  induction xs using lengthInduction with
  | ind xs ih =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons a xs =>
      rw [rank_cons, List.length_cons]
      split
      · exact Nat.le_succ_of_le (ih xs (by simp))
      · have hl : (sweep a xs).length = xs.length := by simp [sweep_exec, sweepExec]
        exact Nat.succ_le_succ (hl ▸ ih (sweep a xs) (by simp [hl]))

def count (xs : List ℕ) := 2^(xs.length - bitRank xs)

theorem count_cons (x : ℕ) (xs : List ℕ) :
    count (x::xs) =
      let r := count (xs.map (clear x))
      if x = 0 then r + r else r := by
  dsimp only [count]
  rw [rank_cons, List.length_cons, List.length_map, sweep_exec, sweepExec]
  split
  · subst x
    have he : xs.map (clear 0) = xs := by
      have hh : clear 0 = id := by funext y; simp [clear_eq]
      rw [hh, List.map_id]
    have hr := rank_le_length xs
    rw [he, Nat.succ_sub hr, pow_succ, Nat.mul_two]
  · rw [Nat.add_sub_add_right]

variable {n k : ℕ}

theorem solve_eq (xs : List (ℕ → ℕ)) (hl : xs.length ≤ n)
    (hb : ∀ f ∈ xs, ∀ i < k, f i < 2^n) :
    solve n (ones n k) (ones n k <<< n) xs.length (xs.map (pack n k)) =
      pack n k (fun i => count (xs.map (fun f => f i))) := by
  induction xs using lengthInduction with
  | ind xs ih =>
    cases xs with
    | nil =>
      rw [List.length_nil, List.map_nil, solve, pack_one]
      rfl
    | cons x xs =>
      let ys := xs.map fun f i => clear (x i) (f i)
      have hy : ys.length = xs.length := List.length_map _
      have hx := hb x List.mem_cons_self
      have hs : ∀ f ∈ ys, ∀ i < k, f i < 2^n := by
        intro f hf i hi
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        exact clear_lt _ (hb g (List.mem_cons_of_mem _ hg) i hi)
      have hg : ones n k <<< n = pack n k (fun _ => 2^n) := by
        rw [Nat.shiftLeft_eq, pack_one, pack_mul]
        simp only [one_mul]
      have he : (xs.map (pack n k)).map (step n (ones n k <<< n) (pack n k x)) =
          ys.map (pack n k) := by
        rw [hg, List.map_map, show ys = xs.map (fun f i => clear (x i) (f i)) from rfl, List.map_map]
        exact List.map_congr_left fun f hf =>
          step_eq hx (hb f (List.mem_cons_of_mem _ hf))
      have ht (i : ℕ) (_ : i < k) : count (ys.map (fun f => f i)) < 2^n := by
        apply Nat.pow_lt_pow_right (by decide)
        rw [List.length_map, hy]
        rw [List.length_cons] at hl
        omega
      rw [List.length_cons, List.map_cons, solve, he, ← hy,
        ih ys (by simp [hy]) (by rw [List.length_cons] at hl; omega) hs,
        hg, twice_eq hx ht]
      refine pack_congr fun i _ => ?_
      simp only [List.map_cons, count_cons, ys, List.map_map, Function.comp_def]

#print axioms solve_eq

end Gruppen2048.Binary.Third.Small.Packed
