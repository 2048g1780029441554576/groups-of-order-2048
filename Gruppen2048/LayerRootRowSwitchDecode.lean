module

public import Gruppen2048.LayerRootRowSwitchInvoice

/-! Compare an actual frame with a representative by its four scalar rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Switch

variable {s : Family 3 4}

abbrev traces (u v : solveSpace s) :=
  (∀ i : Fin 4, u.val.1 (unit i) 0 = v.val.1 (unit i) 0) ∧
  ∀ j : Fin 3, ∀ i : Fin 4, u.val.2 (unit j) (unit i) 0 = v.val.2 (unit j) (unit i) 0

theorem read_row {u v : solveSpace s} (h : traces u v) : u = v := by
  apply Subtype.ext
  apply Prod.ext
  · apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id]
    funext j
    rw [Subsingleton.elim j 0]
    exact h.1 i
  · apply lift_hom_ext
    intro j
    rw [← Interval.unit_single_id]
    apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id]
    funext z
    rw [Subsingleton.elim z 0]
    exact h.2 j i

theorem read_tensor {m n : Switch.Tensor s}
    (ht : traces m.t n.t) (hc : ∀ i, traces (m.c (unit i)) (n.c (unit i))) : m = n := by
  have he : m.c = n.c := by
    apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id]
    exact read_row (hc i)
  cases m
  cases n
  exact congrArg₂ Tensor.mk (read_row ht) he

#print axioms read_tensor

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
