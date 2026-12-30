module

public import Gruppen2048.LayerOrbGate

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

set_option Elab.async false


theorem orbHas8 : ∀ x ∈ orbRowsC8, HasC F8.frame x := by
  have hh : ∀ x ∈ orbRowsC8, GoodC F8.frame (fun v => Sparse.ev F8.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F8.frame) (x := x)
    (q := fun v => Sparse.ev F8.rows v v) (fun v => F8.cr v v) (hh x hx)
#print axioms orbHas8


theorem orbHas9 : ∀ x ∈ orbRowsC9, HasC F9.frame x := by
  have hh : ∀ x ∈ orbRowsC9, GoodC F9.frame (fun v => Sparse.ev F9.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F9.frame) (x := x)
    (q := fun v => Sparse.ev F9.rows v v) (fun v => F9.cr v v) (hh x hx)
#print axioms orbHas9


theorem orbHas10 : ∀ x ∈ orbRowsC10, HasC F10.frame x := by
  have hh : ∀ x ∈ orbRowsC10, GoodC F10.frame (fun v => Sparse.ev F10.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F10.frame) (x := x)
    (q := fun v => Sparse.ev F10.rows v v) (fun v => F10.cr v v) (hh x hx)
#print axioms orbHas10


theorem orbHas11 : ∀ x ∈ orbRowsC11, HasC F11.frame x := by
  have hh : ∀ x ∈ orbRowsC11, GoodC F11.frame (fun v => Sparse.ev F11.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F11.frame) (x := x)
    (q := fun v => Sparse.ev F11.rows v v) (fun v => F11.cr v v) (hh x hx)
#print axioms orbHas11

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
