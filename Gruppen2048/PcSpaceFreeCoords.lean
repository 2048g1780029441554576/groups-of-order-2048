module

public import Gruppen2048.PcSpaceAvoid
public import Gruppen2048.PcSpaceCoords
public import Gruppen2048.PcSpaceTuple
import Mathlib.Tactic.FinCases

/-! Die Unabhängigkeit modulo einem Unterraum in Koordinaten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d k : ℕ}

theorem freeTerm_coords (K : Plane d) (g : BasisChange d) (b : BasisChange k) :
    freeTerm K g b =
      Nat.card {v : Fin k → Vec d // Avoids K (ofColumns v) ∧
        ∀ i, g (v i) = ∑ j, (b (unit i)) j • v j} := by
  refine Nat.card_congr ((coordEquiv d k).subtypeEquiv (fun f => ?_))
  have he : ofColumns (coordEquiv d k f) = f := (coordEquiv d k).symm_apply_apply f
  rw [he, mem_difference_ker_iff]
  rfl

theorem avoids_pair (K : Plane d) (v : Fin 2 → Vec d) :
    Avoids K (ofColumns v) ↔ v 0 ∉ K ∧ v 1 ∉ K ∧ v 0 + v 1 ∉ K := by
  have hn (i : Fin 2) : (unit i : Vec 2) ≠ 0 := by
    intro he
    have := congrFun he i
    simp [unit] at this
  constructor
  · intro h
    refine ⟨fun h0 => hn 0 (h _ (by rwa [ofColumns_unit])),
      fun h1 => hn 1 (h _ (by rwa [ofColumns_unit])),fun hh => ?_⟩
    have he := h (unit 0 + unit 1) (by rwa [map_add,ofColumns_unit,ofColumns_unit])
    have := congrFun he 0
    simp [unit] at this
  · rintro ⟨h0,h1,hs⟩ x hx
    have binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide
    rw [ofColumns_apply,Fin.sum_univ_two] at hx
    rcases binary (x 0) with e0 | e0 <;> rcases binary (x 1) with e1 | e1 <;>
      simp only [e0,e1,zero_smul,one_smul,zero_add,add_zero] at hx
    · funext i; fin_cases i
      · exact e0
      · exact e1
    · exact (h1 hx).elim
    · exact (h0 hx).elim
    · exact (hs hx).elim

end Gruppen2048.Binary.Space
