module

public import Gruppen2048.PcFrameRoute
public import Gruppen2048.PcFramePerm

/-! Blockzugriff mit Zertifikat über alle erreichbaren Indizes. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

def atBlock {α : Type} [Inhabited α] (ls : List (List α)) (i : ℕ) : α :=
  (ls[i / 48]!)[i % 48]!

def represents {α : Type} [Inhabited α] (n : ℕ) (ls : List (List α)) (l : List α) : Prop :=
  (List.range n).map (atBlock ls) = l

theorem represents.get {α : Type} [Inhabited α] {n i : ℕ} {ls : List (List α)} {l : List α}
    (h : represents n ls l) (hi : i < n) : atBlock ls i = l[i]! := by
  unfold represents at h
  subst l
  simp [hi]

end Gruppen2048.PC.Plane
