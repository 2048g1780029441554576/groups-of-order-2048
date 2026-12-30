module

public import Gruppen2048.LayerRootRowSwitchDirect
public import Gruppen2048.LayerRootRowSwitchLookup

/-! No chosen starting point is needed in this comparison. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space.Index

open Third Third.Pairing Third.Wide Third.Support Orb Project

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ms : List Mark} {ps : List (Orb.Pack 3)} {ts : List Ticket}
  (b : Index A ws gs xs)

def Corresponds (hl : Linked gs xs ps ms) (ts : List Ticket) : Prop :=
  ∀ i : Fin xs.length, ∀ j : Fin (ms.get (i.cast hl.rows)).classes.length,
    let m := ms.get (i.cast hl.rows)
    let c := m.classes.get j
    let P := Orb.mat 3 (decode c.rep)
    ∀ hp : P ∈ Motion.group (b.mark i),
    ∀ hw : m.extra + Module.finrank F (b.mark i).val.core = 3,
      Nonempty ((Vec (4*m.extra) × Inputs (chunk ts (i.cast hl.rows) j)) ≃
        Joint (b.mark i) ⟨P,hp⟩ hw)

theorem transport (hl : Linked gs xs ps ms) (hf : factors ms = true)
    (ht : Confirmed ms ts) (hd : Shaped ts) (h : b.Corresponds hl ts) : b.Origin hl ts := by
  intro i j m c P hp hw
  have hb : 4*m.extra + (m.shearBits+m.extra) = 27 :=
    eq_of_beq (List.all_eq_true.mp hf _ (ms.get_mem (i.cast hl.rows)))
  exact match_inputs (b.mark i) ⟨P,hp⟩ hw hb (hd.countClass ht _ j)
    (Classical.choice (h i j hp hw))

#print axioms transport

end Space.Index

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
