module

public import Gruppen2048.PcSpaceTopChart
public import Gruppen2048.PcBlockSize

/-! Blockweise Berechnung der Fixpunktzahlen bei dreidimensionalem Quotienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {e a b : ℕ} {u v : List (List ℕ)}

def liftTotal (e : ℕ) (u : List (List ℕ)) (a : ℕ) :=
  (u.map (liftValue e)).sum = a

instance : Decidable (liftTotal e u a) := by unfold liftTotal; infer_instance

theorem liftTotal.append (ha : liftTotal e u a) (hb : liftTotal e v b) :
    liftTotal e (u ++ v) (a+b) := by
  unfold liftTotal at *
  rw [List.map_append,List.sum_append,ha,hb]

end Gruppen2048.Binary.Space

namespace Gruppen2048.PC

theorem BlockSize.prepend {p : List ℕ} {k : ℕ} {r : Code} {rs : List Code} {m n : ℕ}
    (a : ∃ rows, BasisBlock p k r rows ∧ rows.length = m) (b : BlockSize p k rs n) :
    BlockSize p k (r::rs) (m+n) := by
  obtain ⟨rows,ha,rfl⟩ := a
  exact BlockSize.cons ha b

end Gruppen2048.PC
