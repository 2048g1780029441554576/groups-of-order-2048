module

public import Gruppen2048.CubicWideTables
public import Gruppen2048.CubicWideSolve7

/-! All possible middle spaces up to a change on the first layer
for the two open profiles with middle dimension two. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d m h : ℕ} {ps : Places}

theorem separate_pad (us : List (List ℕ)) (n : ℕ) (hs : separate us = true) :
    separate (us.map fun cs => cs ++ List.replicate n 0) = true := by
  have he (cs : List ℕ) : colSpace (cs ++ List.replicate n 0) = colSpace cs := by
    rw [colSpace,colSpace,values_append,Submodule.span_union]
    refine sup_eq_left.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨x,hx,rfl⟩
    rw [(List.mem_replicate.mp hx).2,unpack_zero]
    exact Submodule.zero_mem _
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [separate,Bool.and_eq_true,List.all_eq_true] at hs
    rw [List.map_cons,separate,Bool.and_eq_true,List.all_eq_true]
    refine ⟨?_,ih hs.2⟩
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have hu := hs.1 v hv
    simp only [Bool.not_eq_true',← Bool.not_eq_true,same_col,he] at hu ⊢
    exact hu

def covers (d m : ℕ) (ps : Places) (rs : List (List ℕ)) : Prop :=
  (images d).length = 67 ∧ (∀ cs ∈ images d, cs.length = d) ∧
  (∀ cs ∈ images d, boundedRank m (products ps cs) = 2 →
    ∃ r ∈ rs, same m (products ps cs) r = true) ∧
  ∀ r ∈ rs, GoodRows 2 m r

def eligible (d h : ℕ) (tb rs : List (List ℕ)) : List (List ℕ) :=
  rs.filter fun r => decide (h ≤ solveDim d tb r)

theorem covered (hp : GoodPlaces d m ps) {rs : List (List ℕ)} (hc : covers d m ps rs)
    (A : Datum d 2 h) (hh : 2 ≤ h) :
    ∃ r ∈ eligible d h (solveTable d ps) rs, ∃ P : First d,
      movedSpace P (middleSpace A.s) = Submodule.span F (vectors (coeffCodec hp) r) := by
  obtain ⟨hn,hl,hr,hg⟩ := hc
  obtain ⟨cs,hcs,P,hP⟩ := move_products hp (forget A) hh (images d) hn
    (separate_pad images4 _ distinct4) hl
  have h2 : boundedRank m (products ps cs) = 2 := by
    rw [vectors_rank (coeffCodec hp),← hP,movedSpace_dim,(forget A).dim]
  obtain ⟨r,hmem,hs⟩ := hr cs hcs h2
  have he : movedSpace P (middleSpace A.s) = Submodule.span F (vectors (coeffCodec hp) r) :=
    hP.trans ((same_iff _ _ _).mp hs)
  refine ⟨r,List.mem_filter.mpr ⟨hmem,decide_eq_true ?_⟩,P,he⟩
  exact A.solve_bound.trans_eq (solve_finrank_moved hp (hg r hmem) P he)

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem cover7 : covers 7 28 places7 planes7 := by unfold covers; decide +kernel

theorem cover6 : covers 6 21 places6 planes6 := by unfold covers; decide +kernel

theorem dimensions7 :
    planes7.map (solveDim 7 solveTable7) = [3,2,2,2,3,2,2,2] := by decide +kernel

theorem dimensions6 :
    planes6.map (solveDim 6 solveTable6) = [3,2,2,2,3,2,2,2] := by decide +kernel

theorem eight (A : Datum 7 2 2) :
    ∃ r ∈ planes7, ∃ P : First 7, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec places_good7) r) := by
  obtain ⟨r,hr,hP⟩ := covered places_good7 cover7 A le_rfl
  exact ⟨r,(List.mem_filter.mp hr).1,hP⟩

theorem two (A : Datum 6 2 3) :
    ∃ r ∈ [[1,2],[2,4]], ∃ P : First 6, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec places_good6) r) := by
  have he : eligible 6 3 solveTable6 planes6 = [[1,2],[2,4]] := by decide +kernel
  have hc := covered places_good6 cover6 A (by decide)
  rw [solveTable6_eq,he] at hc
  exact hc

#print axioms eight
#print axioms two
#print axioms dimensions7

end Gruppen2048.Binary.Third.Wide
