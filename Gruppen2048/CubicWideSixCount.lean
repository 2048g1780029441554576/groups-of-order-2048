module

public import Gruppen2048.CubicWideSix

/-! Recover the number of accepted canonical pairs from two unrestricted sums. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Support

def joint (xs ys : List ℕ) : ℕ := if Nat.beq (boundedRank 4 (xs ++ ys)) 4 then 1 else 0

def score (L : List (List ℕ)) (x y : ℕ) := joint (rowsAt L x) (rowsAt L y)

def space (xs : List ℕ) := Submodule.span F (values 4 xs)
noncomputable def dimension (V : Submodule F (Vec 4)) := Module.finrank F V


theorem joint_eq (xs ys : List ℕ) :
    joint xs ys = if dimension (space xs ⊔ space ys) = 4 then 1 else 0 := by
  have h : boundedRank 4 (xs ++ ys) = dimension (space xs ⊔ space ys) := by
    rw [space,space,← Submodule.span_union,← values_append,boundedRank_eq]; rfl
  simp only [joint,Nat.beq_eq,h]

theorem score_swap (L : List (List ℕ)) (x y : ℕ) : score L x y = score L y x := by
  rw [score,score,joint_eq,joint_eq,sup_comm]

theorem space_add (L : List (List ℕ)) (x y : ℕ) :
    space (rowsAt L (x ^^^ y)) ≤ space (rowsAt L x) ⊔ space (rowsAt L y) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨cs,hcs,rfl⟩ := List.mem_map.mp hz
  have hh (u : ℕ) : unpack 4 (applyBits cs u) ∈ space (rowsAt L u) :=
    Submodule.subset_span ⟨_,List.mem_map.mpr ⟨cs,hcs,rfl⟩,rfl⟩
  have he : unpack 4 (applyBits cs (x ^^^ y)) = unpack 4 (applyBits cs x) +
      unpack 4 (applyBits cs y) := by
    simp only [unpack_applyBits (cols := cs) rfl,unpack_xor,Pi.add_apply,add_smul,
      Finset.sum_add_distrib]
  rw [he]
  exact Submodule.add_mem_sup (hh x) (hh y)

theorem score_shear (L : List (List ℕ)) (x y : ℕ) :
    score L x (x ^^^ y) = score L x y := by
  have h := space_add L x (x ^^^ y)
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h
  have he := le_antisymm (sup_le le_sup_left (space_add L x y)) (sup_le le_sup_left h)
  rw [score,score,joint_eq,joint_eq,he]

theorem score_zero (L : List (List ℕ)) : score L 0 0 = 0 := by
  have h : space (rowsAt L 0) = ⊥ := by
    apply bot_unique
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨cs,hcs,rfl⟩ := List.mem_map.mp hz
    simp [unpack_applyBits (cols := cs) rfl,unpack_zero]
  rw [score,joint_eq,h,sup_bot_eq]
  simp [dimension]

theorem square_weight (k : ℕ) (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0)
    (hs : ∀ x y, f x y = f y x) (ht : ∀ x y, f x (x ^^^ y) = f x y) :
    square k f = 6 * square k (fun x y => if ordered x y then f x y else 0) +
      3 * ∑ y ∈ Finset.range (2^k), f 0 y := by
  have he := square_six k (weight f)
  rw [weight_six f hz hs ht] at he
  have hw : square k f = square k (weight f) := by
    simp only [square,← Finset.mul_sum] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) he
  rw [hw]
  simp only [square,weight,Finset.sum_add_distrib,← mul_ite_zero,← Finset.mul_sum]
  simp

theorem square_list (k : ℕ) (f : ℕ → ℕ → ℕ) :
    square k f = ((List.range (2^k)).map fun x => ((List.range (2^k)).map (f x)).sum).sum := by
  simp only [square,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem sorted_count (k : ℕ) (L : List (List ℕ)) :
    square k (fun x y => if ordered x y then score L x y else 0) =
      ((planeList k).filter (test 4 L)).length := by
  rw [square_list,planeList]
  generalize List.range (2^k) = xs
  suffices ∀ ys : List ℕ, (ys.map fun x => (xs.map fun y =>
      if ordered x y then score L x y else 0).sum).sum =
      ((ys.flatMap fun x => ((xs.filter (ordered x)).map fun y => (x,y))).filter (test 4 L)).length from
    this xs
  intro ys
  induction ys with
  | nil => simp
  | cons x ys ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.filter_append,List.length_append,ih]
    congr 1
    clear ih
    induction xs with
    | nil => rfl
    | cons y xs ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      split
      · rw [ih,List.map_cons,List.filter_cons]
        change (if test 4 L (x,y) then 1 else 0) + _ = _
        split <;> simp [Nat.add_comm]
      · rw [zero_add,ih]

#print axioms sorted_count
#print axioms square_weight

end Gruppen2048.Binary.Third.Wide.Minimal
