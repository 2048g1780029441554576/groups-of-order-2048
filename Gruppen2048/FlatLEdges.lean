module
public import Gruppen2048.FlatLGraph

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


theorem same_key : ∀ i m, enabled i m →
    let n := op i (key i m)
    ; Y m = Y n ∧ dest i m = dest i n ∧
      (∀ a : U, a.val < dimN i → image i m a = image i n a ∧ sh i m a = sh i n a) := by
  intro i
  fin_cases i <;> decide +kernel

theorem next_ok : ∀ s b, let m := op (idx s) b
    ; enabled (idx s) m → has s (Y m) = true → Link s m (nextNode s b) := by decide +kernel

end Gruppen2048.Flat.L
