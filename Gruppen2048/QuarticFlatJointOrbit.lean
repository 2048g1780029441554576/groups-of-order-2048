module

public import Gruppen2048.QuarticFlatJointList
public import Gruppen2048.ChainForest

/-! Weighted sums on a certified forest of invariant moves. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold

open Incidence Gruppen2048.Chain.Forest

variable {A : Type} [Finite A] {rs : List (ℕ × Tr)} {xs : List ℕ}
    {mv : ℕ → ℕ → ℕ} {m : ℕ}

def total : List (ℕ × Tr) → List ℕ → ℕ
  | (_,t) :: trees, v :: vs => (size t + 1) * v + total trees vs
  | _, _ => 0

theorem total_map (w : ℕ → ℕ) (rs : List (ℕ × Tr)) :
    total rs ((rs.map Prod.fst).map w) = (rs.map fun r => (size r.2 + 1) * w r.1).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,List.map_cons,total,ih,List.map_cons,List.sum_cons]

theorem forest_nat (hn : xs.Nodup) (hc : check mv m rs xs = true) (w : ℕ → ℕ)
    (h : ∀ i < m, ∀ x ∈ xs, mv i x ∈ xs ∧ w (mv i x) = w x) :
    (xs.map w).sum = total rs ((rs.map Prod.fst).map w) := by
  have he := forest_sum mv hn hc (f := fun z => (w z : ℤ)) (fun i hi x hx =>
    ⟨(h i hi x hx).1,congrArg (fun n : ℕ => (n : ℤ)) (h i hi x hx).2⟩)
  rw [total_map]
  apply Int.ofNat_injective
  change ((xs.map w).sum : ℤ) = ((rs.map fun r => (size r.2 + 1) * w r.1).sum : ℤ)
  simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one] using he

theorem orbit_tally (R : A → ℕ → Prop) (hn : xs.Nodup) (hs : xs.length = Nat.card A)
    (hu : ∀ a x y, R a x → R a y → x = y) (hx : ∀ x, x ∈ xs ↔ ∃ a, R a x)
    (hc : check mv m rs xs = true) (f : A → ℕ) (w : ℕ → ℕ)
    (h : ∀ a x, R a x → f a = w x)
    (hi : ∀ i < m, ∀ a x, R a x → ∃ b, R b (mv i x) ∧ f b = f a) :
    tally f = total rs ((rs.map Prod.fst).map w) := by
  rw [list_tally R (fun x hz => (hx x).mp hz) hu hn hs.ge f w h]
  apply forest_nat hn hc
  intro i him x hxx
  obtain ⟨a,ha⟩ := (hx x).mp hxx
  obtain ⟨b,hb,he⟩ := hi i him a x ha
  exact ⟨(hx _).mpr ⟨b,hb⟩,(h b _ hb).symm.trans (he.trans (h a x ha))⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
