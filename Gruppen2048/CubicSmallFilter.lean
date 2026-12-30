module

public import Gruppen2048.CubicSmallMix

/-! Mask the packed nullities by a second, simultaneous rank test.
For the map from the universal solution layer only full rank is retained. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

open Pairing Wide

def filtered (n k r a : ℕ) (xs ys : List ℕ) :=
  let u := ones n k
  let g := u <<< n
  let z := solve n u g xs.length xs
  let p := solve n u g ys.length ys
  accumulate n (z &&& mask n g ((g + u * 2^a) - p)) * 2^r / 2^xs.length

abbrev atCount (xs : List (ℕ → ℕ)) (i : ℕ) := count (xs.map (fun f => f i))

variable {n k r a : ℕ}

theorem count_le (xs : List (ℕ → ℕ)) (i : ℕ) : atCount xs i ≤ 2^xs.length := by
  rw [atCount,count,List.length_map]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem filtered_eq (xs ys : List (ℕ → ℕ)) (hr : r ≤ n)
    (hx : xs.length < n) (hy : ys.length < n) (ha : a < n)
    (hb : ∀ f ∈ xs, ∀ i < k, f i < 2^r)
    (hc : ∀ f ∈ ys, ∀ i < k, f i < 2^n)
    (hs : k * 2^xs.length < base n - 1) :
    filtered n k r a (xs.map (pack n k)) (ys.map (pack n k)) =
      ∑ i ∈ Finset.range k, if atCount ys i ≤ 2^a then
        linearValue r (xs.map (fun f => f i)) else 0 := by
  let test (i : ℕ) := 2^n + 2^a - atCount ys i
  have ha' : 2^a < (2:ℕ)^n := Nat.pow_lt_pow_right (by decide) ha
  have hx' (i : ℕ) (_ : i < k) : atCount xs i < 2^n :=
    (count_le xs i).trans_lt (Nat.pow_lt_pow_right (by decide) hx)
  have hy' (i : ℕ) : atCount ys i < 2^n :=
    (count_le ys i).trans_lt (Nat.pow_lt_pow_right (by decide) hy)
  have ht (i : ℕ) (_ : i < k) : test i < base n := by
    rw [base,pow_succ]
    unfold test
    rw [Nat.mul_two]
    exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_left ha' _)
  have he : ones n k <<< n = pack n k (fun _ => 2^n) := by
    rw [Nat.shiftLeft_eq,pack_one,pack_mul]
    simp only [one_mul]
  have hw : ones n k * 2^a = pack n k (fun _ => 2^a) := by
    rw [pack_one,pack_mul]
    simp only [one_mul]
  have hu : (∑ i ∈ Finset.range k, if 2^n ≤ test i then atCount xs i else 0) < base n - 1 := by
    apply lt_of_le_of_lt _ hs
    calc
      _ ≤ ∑ _ ∈ Finset.range k, 2^xs.length := by
        refine Finset.sum_le_sum fun i _ => ?_
        split
        · exact count_le xs i
        · exact Nat.zero_le _
      _ = _ := by simp
  dsimp only [filtered]
  rw [List.length_map,List.length_map,solve_eq xs hx.le (fun f hf i hi =>
    (hb f hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hr)),solve_eq ys hy.le hc,
    he,hw,pack_add,pack_sub n (f := fun _ => 2^n + 2^a) (g := atCount ys) (k := k) (fun i _ => (hy' i).le.trans (Nat.le_add_right _ _)),
    select hx' ht,pack_sum _ _ _ hu]
  apply Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : 2^n ≤ test i ↔ atCount ys i ≤ 2^a := by
    unfold test
    have := Nat.two_pow_pos n
    omega
  simp only [h]
  split
  · have hb' : ∀ x ∈ xs.map (fun f => f i), x < 2^r := by
      intro x hx'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx'
      exact hb f hf i (Finset.mem_range.mp hi)
    simpa only [List.length_map,atCount] using count_scale r _ hb'
  · simp

theorem full_rank {h t : ℕ} (ht : h ≤ t) (ys : List ℕ) (hl : ys.length = t)
    (hb : ∀ y ∈ ys, y < 2^h) :
    count ys ≤ 2^(t-h) ↔ boundedRank h ys = h := by
  have he : boundedRank h ys = bitRank ys := by
    rw [boundedRank]
    have hm : ys.map (· % 2^h) = ys := by
      trans ys.map id
      · exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hb x hx)
      · exact List.map_id _
    rw [hm]
  have hu := bounded_le h ys
  rw [count,hl,← he,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  omega

#print axioms filtered_eq
#print axioms full_rank

end Gruppen2048.Binary.Third.Small.Packed
