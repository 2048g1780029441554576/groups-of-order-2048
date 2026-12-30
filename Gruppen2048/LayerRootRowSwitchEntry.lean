module

public import Gruppen2048.LayerRootRowSwitchDecode
public import Gruppen2048.LayerSwitchView

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch

set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} (b : Index A ws gs xs)

abbrev Credit := ℕ × ℕ

def Index.Entry (a : Frame 3 4 3 1) (c : Credit) : Prop :=
  Tall.fee a = c.2 ∧ ∃ i : Fin xs.length, i.val = c.1 ∧
    ∃ U : Rooms (b.mark i) 3, key ((b.mark i).frame U) = key a

theorem Index.entry (a : Frame 3 4 3 1) (i : Fin xs.length) (j : Fin gs.length)
    (z v : ℕ) (u : Switch.Mark A.s) (hu : ∃ U : Rooms u 3, key (u.frame U) = key a)
    (hp : u.val = interpret A z) (hz : z < 2^(4*h))
    (he : z = runCols ws ((xs.get i).images.get (j.cast (b.ok _ (xs.get_mem i)).len)))
    (hv : Tall.fee a = v) : b.Entry a (i.val,v) := by
  obtain ⟨U,hU⟩ := hu
  obtain ⟨W,hw,_⟩ := Switch.Mark.pullback (flip ((b.image i j u hp hz).mpr he)) U
  exact ⟨hv,i,rfl,W,(key_eq.mpr ⟨_,hw⟩).trans hU⟩

theorem frame_room (a : Frame 3 4 3 1) :
    ∃ U : Rooms (fromFrame a) 3, key ((fromFrame a).frame U) = key a := by
  obtain ⟨U,hU⟩ := ownRoom a
  exact ⟨U,key_eq.mpr ⟨_,hU⟩⟩

#print axioms Index.entry
#print axioms frame_room

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
