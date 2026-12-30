module

public import Gruppen2048.CubicCell

/-! Die Auswertung durchläuft die erste Linearform nur dann weiter,
wenn sie unter dem dualen Operator fest bleibt. Die zweite Linearform
wird durch den Test auf eine kanonische Wahl eingeschränkt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d m k : ℕ} {P : First d} {ps : Places} {gs : List ℕ}

def tails (n : ℕ) (gs : List ℕ) (l : ℕ) : List (ℕ × ℕ) :=
  if applyBits gs l = l then
    ((List.range n).filter (validPair gs l)).map (fun b => (l,b))
  else []

def linePairs (d : ℕ) (gs : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2^d)).flatMap (tails (2^d) gs)

theorem map_flatMap_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem map_filter_sum {α : Type} (xs : List α) (f : α → Bool) (g : α → ℕ) :
    ((xs.filter f).map g).sum = (xs.map (fun x => if f x then g x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h,ih]

theorem tails_sum (n : ℕ) (gs : List ℕ) (l : ℕ) (w : ℕ × ℕ → ℕ) :
    ((tails n gs l).map w).sum =
      ((List.range n).map fun b => if validPair gs l b then w (l,b) else 0).sum := by
  unfold tails
  split
  next => rw [List.map_map,map_filter_sum]; rfl
  next h =>
    have hn (b : ℕ) : ¬ validPair gs l b = true :=
      fun hb => h ((validPair_nat_iff gs l b).mp hb).2.2.2.1
    simp [hn]

theorem pairs_sum (d : ℕ) (gs : List ℕ) (w : ℕ × ℕ → ℕ) :
    ((linePairs d gs).map w).sum = ∑ u : Fin (2^d) × Fin (2^d),
      if validPair gs u.1.val u.2.val then w (u.1.val,u.2.val) else 0 := by
  let f (l b : ℕ) := if validPair gs l b then w (l,b) else 0
  have aux (n : ℕ) (g : ℕ → ℕ) :
      ∑ i : Fin n, g i.val = ((List.range n).map g).sum :=
    (Fin.sum_univ_eq_sum_range g n).trans (sum_range_list g n)
  rw [linePairs,map_flatMap_sum,Fintype.sum_prod_type]
  change _ = ∑ i : Fin (2^d), ∑ j : Fin (2^d), f i.val j.val
  simp only [tails_sum,← aux]
  rfl

theorem linePairs_mem (d : ℕ) (gs : List ℕ) (l b : ℕ) :
    (l,b) ∈ linePairs d gs ↔ l < 2^d ∧ b < 2^d ∧ validPair gs l b = true := by
  simp only [linePairs,List.mem_flatMap,List.mem_range,tails]
  constructor
  · rintro ⟨i,hi,h⟩
    split at h
    · obtain ⟨j,hj,hij⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
      exact ⟨hi,List.mem_range.mp (List.mem_filter.mp hj).1,(List.mem_filter.mp hj).2⟩
    · simp at h
  · rintro ⟨hl,hb,hv⟩
    refine ⟨l,hl,?_⟩
    rw [ite_eq_left ((validPair_nat_iff gs l b).mp hv).2.2.2.1]
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr hb,hv⟩,rfl⟩

theorem lineSum_pairs (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (hk : k ≤ 4) :
    Intrinsic.lineSum (e := k+2) (by omega) P =
    ((linePairs d gs).map fun p => lineCell d m k ps gs p.1 p.2).sum := by
  let := Fintype.ofFinite (LineKey P)
  unfold Intrinsic.lineSum
  rw [pairs_sum]
  refine Fintype.sum_of_injective (pairKey P) (pairKey_inj P) _ _ ?_ ?_
  · intro u hu
    exact ite_eq_right (fun h => hu ((validPair_range hg.apply u).mp h))
  · intro a
    rw [ite_eq_left ((validPair_range hg.apply _).mpr ⟨a,rfl⟩),
      pairKey_fst_val,pairKey_snd_val,lineCell_eq hp hg a hk]

end Gruppen2048.Binary.Third.Pairing
