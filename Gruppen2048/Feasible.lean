module

public import Gruppen2048.Restrictions
public import Gruppen2048.CyclicLayer
public import Gruppen2048.LastPair
public import Gruppen2048.SmallSecond
public import Gruppen2048.DoubleTwoRank
public import Gruppen2048.TwoSinglesStrong
public import Gruppen2048.TwoGenerator

/-!
Notwendige Bedingungen schließen ganze Familien von Profilen aus.
Die verkürzte Summe gilt ohne Rückgriff auf eine Zähltabelle.
-/

@[expose] public section

namespace Gruppen2048

def startPossible : Shape → Bool
  | d :: e :: tail => decide (e ≤ d * (d+1) / 2) && (e != 1 || tail.all (· == 1))
  | _ => true

private theorem triangle (d : ℕ) (h : d ≤ 11) :
    Fintype.card (Binary.Pair d) = d * (d+1) / 2 := by
  have aux : ∀ i : Fin 12, Fintype.card (Binary.Pair i.val) = i.val * (i.val+1) / 2 := by
    decide +kernel
  exact aux ⟨d,by omega⟩

theorem profile_startPossible (t : T) : startPossible (profile t) = true := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change startPossible (profile (isoType a)) = true
  cases h : profile (isoType a) with
  | nil => rfl
  | cons d p =>
    cases p with
    | nil => rfl
    | cons e l =>
      obtain ⟨hd, he, ht⟩ := first_two_layers h
      have hs := profile_sum (isoType a)
      rw [h, List.sum_cons, List.sum_cons] at hs
      have hb := second_rank_bound (isoType a)
      rw [he, hd, triangle d (by omega)] at hb
      simp only [startPossible, decide_eq_true hb, Bool.true_and, Bool.or_eq_true, bne_iff_ne,
        List.all_eq_true, beq_iff_eq]
      by_cases h1 : e = 1
      · right
        have hcyc := cyclic_of_second_one (order_law a) (by
          rw [← layer_order a 1, he, h1, pow_one])
        intro x hx
        obtain ⟨i, hi, hlt, rfl⟩ := ht x hx
        exact cyclic_tail a hcyc i (by omega) hlt
      · exact Or.inl h1

def growsWithin (p : Shape) : Bool :=
  (List.range (p.length - 2)).all fun i => decide (p[i+2]! ≤ (p[0]! + 1) * p[i+1]!)

def lowRanks (p : Shape) : Bool := decide (
  ((p[1]?.getD 0) = 2 → (p[2]?.getD 0) ≤ 3) ∧ ((p[0]?.getD 0) = 2 → (p[2]?.getD 0) ≤ 5) ∧
  ((p[1]?.getD 0) = 2 → (p[2]?.getD 0) = 2 → (p[3]?.getD 0) ≤ 2) ∧
  ((p[0]?.getD 0) = 2 → (p[2]?.getD 0) = 2 → (p[3]?.getD 0) ≤ 3) ∧
  ((p[3]?.getD 0) = 1 → (p[4]?.getD 0) ≤ min (p[0]?.getD 0) (p[1]?.getD 0)) ∧
  ((p[4]?.getD 0) = 1 → (p[5]?.getD 0) ≤ min (p[0]?.getD 0) (p[1]?.getD 0)) ∧
  ((p[1]?.getD 0) = 2 ∨ ((p[2]?.getD 0) = 2 ∧ (p[3]?.getD 0) = 1) →
    (p[4]?.getD 0) = 1 → (p[5]?.getD 0) ≤ 1))

def thinTail (p : Shape) : Bool :=
  (p[2]?.getD 0 != 1) || (List.range (p.length - 2)).all fun i => decide (p[i+2]! ≤ 1)

def possible (p : Shape) := startPossible p && growsWithin p && lowRanks p && thinTail p

theorem profile_at (t : T) {i : ℕ} (hi : i < height t) :
    (profile t)[i]! = layer t i := by
  rw [profile, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
    Option.getD_some, List.getElem_map, List.getElem_range]

theorem profile_at_all (t : T) (i : ℕ) : (profile t)[i]?.getD 0 = layer t i := by
  by_cases hi : i < height t
  · have he := profile_at t hi
    rw [List.getElem!_eq_getElem?_getD] at he
    exact he
  have he := (height_le_iff t i).mp (Nat.le_of_not_gt hi)
  have ho : (profile t)[i]? = none := List.getElem?_eq_none (by rw [profile_length]; omega)
  rw [ho, layer, he, Nat.zero_sub]
  rfl

theorem profile_possible (t : T) : possible (profile t) = true := by
  have hl : lowRanks (profile t) = true := by
    apply decide_eq_true
    simp only [profile_at_all]
    exact ⟨small_second_bound t, rank_two_third t, double_two_fourth t, rank_two_fourth t,
      single_growth t 3 (by decide), single_growth t 4 (by decide), two_singles_strong t⟩
  have ht : thinTail (profile t) = true := by
    rw [thinTail, profile_at_all, Bool.or_eq_true, bne_iff_ne, List.all_eq_true]
    by_cases h : layer t 2 = 1
    · right
      intro i hi
      rw [List.mem_range, profile_length] at hi
      apply decide_eq_true
      rw [profile_at t (by omega)]
      exact third_single_tail t h (i+2) (by omega)
    · exact Or.inl h
  rw [possible, ht, Bool.and_true, profile_startPossible, hl, Bool.and_true, Bool.true_and, growsWithin, List.all_eq_true]
  intro i hi
  rw [List.mem_range, profile_length] at hi
  apply decide_eq_true
  rw [profile_at t (i := i+2) (by omega), profile_at t (i := 0) (by omega),
    profile_at t (i := i+1) (by omega)]
  exact next_layer_bound t (i+1) (by omega)

theorem excluded_zero (p : Shape) (h : possible p = false) : profileCount p = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨⟨t, rfl⟩⟩ := (Nat.card_pos_iff.mp hp).1
  rw [profile_possible] at h
  contradiction

def remaining (c : ℕ) := (candidates c).filter possible

theorem remaining_iff (p : Shape) (c : ℕ) :
    p ∈ remaining c ↔ Admissible c p ∧ possible p = true := by
  rw [remaining, List.mem_filter, candidate_iff]

theorem profile_remaining (t : T) (c : ℕ) (hc : c < 11) :
    profile t ∈ remaining c ↔ height t = c := by
  rw [remaining_iff, and_iff_left (profile_possible t)]
  exact ⟨fun h => (profile_length t).symm.trans h.1,
    fun h => h ▸ admissible_profile t (h.trans_lt hc)⟩

theorem sum_remaining (c : ℕ) (hc : c < 11) :
    classCount c = ((remaining c).map profileCount).sum :=
  count_fibers profile _ ((candidates_nodup c).filter _) (fun t => height t = c)
    (fun t => profile_remaining t c hc)

theorem matches_iff_remaining {rs : Table} {c n : ℕ} (hv : Valid c rs n)
    (hr : ∀ r ∈ rs, possible r.1 = true) :
    Matches c rs ↔ ∀ p ∈ remaining c, profileCount p = predicted p rs := by
  rw [matches_iff_candidates hv]
  refine ⟨fun h p hp => h p (List.mem_filter.mp hp).1, ?_⟩
  intro h p hp
  cases he : possible p with
  | true => exact h p (List.mem_filter.mpr ⟨hp, he⟩)
  | false =>
    have hn : p ∉ rs.map Prod.fst := by
      intro hmem
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hmem
      rw [hr r hr'] at he
      contradiction
    rw [excluded_zero p he, predicted_absent hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem remaining_counts :
    ([2,3,4,5,6,7,8,9,10].map (fun c => (remaining c).length)) =
      [7,18,25,25,16,9,4,2,1] := by decide +kernel

theorem excluded_count :
    (([2,3,4,5,6,7,8,9,10].map (fun c => (candidates c).length)).sum -
      ([2,3,4,5,6,7,8,9,10].map (fun c => (remaining c).length)).sum) = 404 := by
  rw [candidate_counts, remaining_counts]
  decide

end Gruppen2048
