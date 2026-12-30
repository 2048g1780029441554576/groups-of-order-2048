module
public import Gruppen2048.ShortNextLayer

@[expose] public section
namespace Gruppen2048.PC.Mark.Slope

set_option maxRecDepth 65536

theorem nextNoColumn {rs : Code} {n k : ℕ} (hb : Bounded rs) (hl : rs.length = n+k)
    (ht : (List.range k).all (fun j => directTerminal rs (n+j)) = true)
    (he : (reducedAxes rs).all (fun v => (v &&& layerMask n k rs) == 0) = true) :
    viable rs (growsLayer n k) = [] := by
  apply fastLayer_of_check hb hl ht
  rw [reducedAxes_eq] at he
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b h
  obtain ⟨hb, hg⟩ := List.mem_filter.mp h
  have hz := Plane.combos_and_eq_zero (g := layerMask n k rs) (Plane.normalCols rs)
    (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp he a ha)) b (Plane.mem_combos_normalCols hb)
  simp [fastLayer, hz] at hg

#print axioms nextNoColumn
end Gruppen2048.PC.Mark.Slope
