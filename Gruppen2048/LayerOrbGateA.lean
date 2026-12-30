module

public import Gruppen2048.LayerOrbGate

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

set_option Elab.async false


theorem orbHas1 : ∀ x ∈ orbRowsC1, HasC F1.frame x := by
  have hh : ∀ x ∈ orbRowsC1, GoodC F1.frame (fun v => Sparse.ev F1.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F1.frame) (x := x)
    (q := fun v => Sparse.ev F1.rows v v) (fun v => F1.cr v v) (hh x hx)
#print axioms orbHas1


theorem orbHas2 : ∀ x ∈ orbRowsC2, HasC F2.frame x := by
  have hh : ∀ x ∈ orbRowsC2, GoodC F2.frame (fun v => Sparse.ev F2.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F2.frame) (x := x)
    (q := fun v => Sparse.ev F2.rows v v) (fun v => F2.cr v v) (hh x hx)
#print axioms orbHas2


theorem orbHas3 : ∀ x ∈ orbRowsC3, HasC F3.frame x := by
  have hh : ∀ x ∈ orbRowsC3, GoodC F3.frame (fun v => Sparse.ev F3.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F3.frame) (x := x)
    (q := fun v => Sparse.ev F3.rows v v) (fun v => F3.cr v v) (hh x hx)
#print axioms orbHas3

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
