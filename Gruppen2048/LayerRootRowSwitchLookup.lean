module

public import Gruppen2048.LayerRootRowSwitchBridge

/-! Supply one family of coordinate maps for each actual matrix class. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Third.Support Orb Project

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ms : List Mark} {ps : List (Orb.Pack 3)} {ts : List Ticket} {v : ℕ}

def factors (ms : List Mark) :=
  ms.all fun m => 4*m.extra + (m.shearBits+m.extra) == 27

namespace Index

variable (b : Index A ws gs xs)

def Coordinates (hl : Linked gs xs ps ms) (ts : List Ticket) : Prop :=
  ∀ i : Fin xs.length, ∀ j : Fin (ms.get (i.cast hl.rows)).classes.length,
    let m := ms.get (i.cast hl.rows)
    let c := m.classes.get j
    let P := Orb.mat 3 (decode c.rep)
    ∀ hp : P ∈ Motion.group (b.mark i),
    ∀ hw : m.extra + Module.finrank F (b.mark i).val.core = 3,
      ∃ q : Witnesses (b.mark i) ⟨P,hp⟩ hw,
        Compares (b.mark i) ⟨P,hp⟩ hw q (chunk ts (i.cast hl.rows) j) (schedule m.extra)

theorem origin (hl : Linked gs xs ps ms) (hc : Checked ms v)
    (hf : factors ms = true) (h : b.Coordinates hl ts) : b.Origin hl ts := by
  intro i j m c P hp hw
  obtain ⟨q,hq⟩ := h i j hp hw
  have he : m.extra ≤ 2 := by
    have hh : 1 ≤ m.rank := (CheckedRow hc (i.cast hl.rows)).1
    unfold Mark.extra
    omega
  have hb : 4*m.extra + (m.shearBits+m.extra) = 27 :=
    eq_of_beq (List.all_eq_true.mp hf _ (ms.get_mem (i.cast hl.rows)))
  exact priced _ _ _ q he hb hq

end Index

#print axioms Index.origin

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
