module

public import Gruppen2048.PcSpaceTop

/-! Berechnung aus einer endlichen Liste von Matrizen mit Erreichbarkeitsnachweis. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

def liftValue (e : ℕ) (m : List ℕ) :=
  liftNumber (e+3) (topCols e) m (topCut e m)

abbrev topAction (e n : ℕ) (ms : List (List ℕ)) :=
  (rightGroup (family (e+3) n ms)).subtype

namespace RightTable

variable (h : RightTable (e+3) n ms gens route)

include h

theorem top_forward (hs : ms.all (topStable e) = true)
    (a : rightGroup (family (e+3) n ms)) (x : Vec (e+3)) (hx : x ∈ (topThree e).ker) :
    a.val x ∈ (topThree e).ker := by
  obtain ⟨i,hi⟩ := rightGroup_rep _ h.has_id a
  have he := encodes_matrix hi (h.line i)
  have hc := List.all_eq_true.mp hs _ (route_entry_mem (by rw [h.len]; exact i.isLt))
  rw [LinearMap.mem_ker,topThree_comm he hc, LinearMap.mem_ker.mp hx, map_zero]

theorem top_preserves (hs : ms.all (topStable e) = true) :
    Preserves (topAction e n ms) (topThree e).ker := by
  intro a x
  refine ⟨h.top_forward hs a x,fun hx => ?_⟩
  have hh := h.top_forward hs a⁻¹ (a.val x) hx
  exact (act_inv_act (topAction e n ms) a x) ▸ hh

theorem count_top (hs : ms.all (topStable e) = true) :
    number (topAction e n ms) (freePredicate (topThree e).ker 3) =
      (ms.map (liftValue e)).sum / n := by
  let ρ := topAction e n ms
  let := finite_basis (e+3)
  obtain ⟨σ,hσ⟩ := descends ρ (topThree e) (topThree_surjective e) (h.top_forward hs)
  obtain ⟨t,ht,he⟩ := h.uniform
  have hsum : (∑ i, liftTerm (topThree e) (ρ (t i)) (σ (t i))) =
      (ms.map (liftValue e)).sum := by
    apply sum_from_list _ _ h.len
    intro i
    exact liftNumber_eq (topThree_cols e) (he i) (topCut_encodes (he i) (hσ (t i)))
  exact (number_lift ρ σ (topThree e) hσ t ht).trans (congrArg (· / n) hsum)

end RightTable

end Gruppen2048.Binary.Space
