module

public import Gruppen2048.ChainDuoFull

/-! # Lage des Wachstums in der Maske (d = 4, e = 4) -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC Gruppen2048.PC.Mark

/-- Relation „u konjugiert v“ in einer angehobenen Präsentation. -/
theorem phi_bits {G : Type} [Group G] {b : ℕ} {ws : List G} {z : G} (h : Relations (liftCode (rowsPhi 5) b) (ws ++ [z])) (hl : ws.length = 5) :
    ∃ w0 w1 w2 w3 t, ws = [w0,w1,w2,w3,t] ∧ w0*t*w0⁻¹ = (if b.testBit 4 then z*t else t) ∧ w1*t*w1⁻¹ = (if b.testBit 8 then z*t else t) ∧
      w2*t*w2⁻¹ = (if b.testBit 11 then z*t else t) ∧ w3*t*w3⁻¹ = (if b.testBit 13 then z*t else t) := by
  match ws, hl with
  | [w0,w1,w2,w3,t], _ =>
    refine ⟨w0,w1,w2,w3,t,rfl,?_⟩
    obtain ⟨⟨⟨⟨_,_,h3⟩,_,h2⟩,_,h1⟩,_,h0⟩ := h
    have e : ∀ (n k : ℕ), (b >>> n).testBit k = b.testBit (n+k) := fun n k => Nat.testBit_shiftRight ..
    simp only [rowsPhi,Extension.putRow,Extension.putImages,Extension.putWord,List.range_succ,List.range_zero,List.map_cons,List.map_nil,
      List.nil_append,List.append_eq,List.cons_append,List.length_cons,List.length_nil,List.cons.injEq,← Nat.shiftRight_add,e] at h0 h1 h2 h3
    refine ⟨?_,?_,?_,?_⟩
    · refine h0.2.2.2.1.trans ?_
      split <;> simp [word]
    · refine h1.2.2.1.trans ?_
      split <;> simp [word]
    · refine h2.2.1.trans ?_
      split <;> simp [word]
    · refine h3.1.trans ?_
      split <;> simp [word]

end Gruppen2048.Chain.Two.Duo
