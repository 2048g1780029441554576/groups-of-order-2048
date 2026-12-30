module

public import Gruppen2048.LayerBatch

/-! Große Prüfungen in unabhängige Kernelentscheidungen zerlegen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

theorem join_checked {xs ys : List Block} {a b : ℕ}
    (hx : checked xs = true ∧ total xs = a)
    (hy : checked ys = true ∧ total ys = b) :
    checked (xs ++ ys) = true ∧ total (xs ++ ys) = a + b := by
  constructor
  · rw [checked,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨hx.1,hy.1⟩
  · rw [total,List.map_append,List.sum_append]
    exact congrArg₂ (· + ·) hx.2 hy.2

end Gruppen2048.Binary.Fourth.Layer.Eval
