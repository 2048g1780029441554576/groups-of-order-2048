module

public import Gruppen2048.CubicSmallStripe

/-! Concatenation of pivot charts and bounds on their column products. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

def size : List Chart → ℕ
  | [] => 0
  | (q,_)::xs => 2^q + size xs

def combine (m q : ℕ) (cs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < 2^q then atColumn m i cs else f (i - 2^q)

def patterns (m t : ℕ) : List Chart → List (ℕ → ℕ)
  | [] => List.replicate t (fun _ => 0)
  | (q,cs)::xs => cs.zipWith (combine m q) (patterns m t xs)

def Good (h : ℕ) (L : List Chart) : Prop :=
  ∀ c ∈ L, ∀ cs ∈ c.2, cs.length ≤ h ∧ ∀ x ∈ cs, x < c.1 + 2

theorem pack_combine (n m q l : ℕ) (cs : List ℕ) (f : ℕ → ℕ)
    (hc : ∀ c ∈ cs, c < q+2) :
    column n m q cs + (pack n l f <<< ((n+1)*2^q)) =
      pack n (2^q+l) (combine m q cs f) := by
  rw [column_eq n m q cs hc, Nat.shiftLeft_eq, pow_mul]
  change pack _ _ _ + pack n l f * base n ^ (2^q) = _
  rw [pack, pack, pack, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [combine, ite_eq_left (Finset.mem_range.mp hi)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [combine, ite_eq_right (by omega), Nat.add_sub_cancel_left, add_comm (2^q) i,
      pow_add, mul_assoc]

theorem charts_eq (n m t h : ℕ) (L : List Chart) (hc : Good h L) :
    charts n m t L = (patterns m t L).map (pack n (size L)) := by
  induction L with
  | nil => simp [charts, patterns, size, pack]
  | cons c xs ih =>
    obtain ⟨q, cs⟩ := c
    rw [charts, patterns, size, ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)),
      List.zipWith_map_right, List.map_zipWith]
    have he (fs : List (ℕ → ℕ)) (ys : List (List ℕ)) (hs : ∀ y ∈ ys, y ∈ cs) :
        ys.zipWith (fun y f => column n m q y + (pack n (size xs) f <<< ((n+1)*2^q))) fs =
        ys.zipWith (fun y f => pack n (2^q+size xs) (combine m q y f)) fs := by
      induction ys generalizing fs with
      | nil => simp
      | cons y ys ih' =>
        cases fs with
        | nil => simp
        | cons f fs =>
          rw [List.zipWith_cons_cons, List.zipWith_cons_cons,
            pack_combine n m q _ y f (hc _ List.mem_cons_self _ (hs y List.mem_cons_self)).2,
            ih' fs (fun z hz => hs z (List.mem_cons_of_mem _ hz))]
    exact he _ _ (fun _ hy => hy)

theorem atBit_le (i c : ℕ) : atBit i c ≤ 1 := by
  match c with
  | 0 => exact Nat.zero_le _
  | 1 => exact le_rfl
  | j+2 => simp [atBit, Bool.toNat_le]

theorem column_lt {y m : ℕ} (hy : y < 2^m) (i : ℕ) (cs : List ℕ) :
    atColumn m i cs * y < 2^(m*cs.length) := by
  induction cs with
  | nil => simp [atColumn]
  | cons c cs ih =>
    rw [atColumn, add_mul, List.length_cons, Nat.mul_succ, pow_add, mul_right_comm _ (2^m) y]
    have hc : atBit i c * y < 2^m := (Nat.mul_le_mul_right y (atBit_le i c)).trans_lt
      (by simpa using hy)
    exact lt_of_lt_of_le (Nat.add_lt_add_right hc _)
      (by rw [add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ih)

theorem patterns_lt {y m t h : ℕ} (hy : y < 2^m) (L : List Chart) (hc : Good h L)
    (f : ℕ → ℕ) (hf : f ∈ patterns m t L) (i : ℕ) (hi : i < size L) :
    f i * y < 2^(m*h) := by
  induction L generalizing f i with
  | nil => simp [size] at hi
  | cons c xs ih =>
    obtain ⟨q, cs⟩ := c
    rw [patterns, ← List.map_uncurry_zip_eq_zipWith] at hf
    obtain ⟨⟨a,g⟩, hag, rfl⟩ := List.mem_map.mp hf
    obtain ⟨ha,hg⟩ := List.of_mem_zip hag
    change combine m q a g i * y < _
    rw [combine]
    split
    · have hlen := (hc _ List.mem_cons_self a ha).1
      exact (column_lt hy i a).trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left m hlen))
    · rw [size] at hi
      exact ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) _ hg _ (by omega)

#print axioms charts_eq
#print axioms patterns_lt

end Gruppen2048.Binary.Third.Small.Packed
