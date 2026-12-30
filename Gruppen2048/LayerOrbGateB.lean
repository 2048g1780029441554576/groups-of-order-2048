module

public import Gruppen2048.LayerOrbGate

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

set_option Elab.async false


theorem orbHas4 : ∀ x ∈ orbRowsC4, HasC F4.frame x := by
  have hh : ∀ x ∈ orbRowsC4, GoodC F4.frame (fun v => Sparse.ev F4.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F4.frame) (x := x)
    (q := fun v => Sparse.ev F4.rows v v) (fun v => F4.cr v v) (hh x hx)
#print axioms orbHas4


theorem orbHas5 : ∀ x ∈ orbRowsC5, HasC F5.frame x := by
  have hh : ∀ x ∈ orbRowsC5, GoodC F5.frame (fun v => Sparse.ev F5.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F5.frame) (x := x)
    (q := fun v => Sparse.ev F5.rows v v) (fun v => F5.cr v v) (hh x hx)
#print axioms orbHas5


theorem orbHas6 : ∀ x ∈ orbRowsC6, HasC F6.frame x := by
  have hh : ∀ x ∈ orbRowsC6, GoodC F6.frame (fun v => Sparse.ev F6.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F6.frame) (x := x)
    (q := fun v => Sparse.ev F6.rows v v) (fun v => F6.cr v v) (hh x hx)
#print axioms orbHas6


theorem orbHas7 : ∀ x ∈ orbRowsC7, HasC F7.frame x := by
  have hh : ∀ x ∈ orbRowsC7, GoodC F7.frame (fun v => Sparse.ev F7.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F7.frame) (x := x)
    (q := fun v => Sparse.ev F7.rows v v) (fun v => F7.cr v v) (hh x hx)
#print axioms orbHas7

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
