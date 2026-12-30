module

public import Gruppen2048.LayerRootRowSwitchAmount0
public import Gruppen2048.LayerRootRowSwitchAmount1
public import Gruppen2048.LayerRootRowSwitchAmount2
public import Gruppen2048.LayerRootRowSwitchAmount3
public import Gruppen2048.LayerRootRowSwitchAmount4
public import Gruppen2048.LayerRootRowSwitchAmount5
public import Gruppen2048.LayerRootRowSwitchAmount6
public import Gruppen2048.LayerRootRowSwitchAmount7
public import Gruppen2048.LayerRootRowSwitchAmount8
public import Gruppen2048.LayerRootRowSwitchAmount9
public import Gruppen2048.LayerRootRowSwitchAmount10
public import Gruppen2048.LayerRootRowSwitchAmount11
public import Gruppen2048.LayerRootRowSwitchAmount12
public import Gruppen2048.LayerRootRowSwitchAmount13
public import Gruppen2048.LayerRootRowSwitchAmount14

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Amounts

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

structure Paid (xs : List (List Mark)) (vs : List ℕ) : Prop where
  checked : List.Forall₂ Checked xs vs
  totals : xs.map total = vs

theorem first : Paid [] [] := ⟨.nil,rfl⟩

theorem step {x : List Mark} {xs : List (List Mark)} {v : ℕ} {vs : List ℕ}
    (h : Checked x v) (hs : Paid xs vs) : Paid (x::xs) (v::vs) :=
  ⟨.cons h hs.checked,by rw [List.map_cons,h.amount,hs.totals]⟩

def tables : List (List Mark) := [Amount0.marks,Amount1.marks,Amount2.marks,Amount3.marks,Amount4.marks,Amount5.marks,Amount6.marks,Amount7.marks,Amount8.marks,Amount9.marks,Amount10.marks,Amount11.marks,Amount12.marks,Amount13.marks,Amount14.marks]
def values : List ℕ := [17018,18558,6040,35088,14806,44691,18922,16220,123126,33570,312662,868538,124856,53038,1718031]

theorem paid : Paid tables values :=
  (step Amount0.charged
    (step Amount1.charged
    (step Amount2.charged
    (step Amount3.charged
    (step Amount4.charged
    (step Amount5.charged
    (step Amount6.charged
    (step Amount7.charged
    (step Amount8.charged
    (step Amount9.charged
    (step Amount10.charged
    (step Amount11.charged
    (step Amount12.charged
    (step Amount13.charged
    (step Amount14.charged
    first)))))))))))))))

theorem amounts : (tables.map total).sum = 3405164 := by
  rw [paid.totals]
  rfl

#print axioms paid
#print axioms amounts

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Amounts
