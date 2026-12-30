module

public import Gruppen2048.QuarticFlatIncData

/-! Construct a fixed packet from each of the two decoration types. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d} (c : Character P) (n : Mark P c.val) (J : Plane (drift P))

abbrev Upper (C n : Covec d) (J : Plane (drift P)) :=
  {p : Coeffs d // p ∈ lines C n ∧ shift P p = 0 ∧ p ∉ floorSpace C J} × floorSpace C J

abbrev Rows (C n : Covec d) (J : Plane (drift P)) :=
  {q : Coeffs d // shift P q ∈ floorSpace C J ∧ q ∉ floorSpace C J ∧ (Blank C n ∨ q ∈ products C)}

abbrev Lower (C n : Covec d) (J : Plane (drift P)) :=
  (floorSpace C J ⊓ LinearMap.ker (shift P) : Submodule F (Coeffs d)) × Rows C n J

def upperPacket (a : Upper c.val n.val J) : Packet.Fixed P :=
  let u : Packet d := {
    C := c.val
    nz := c.property.1
    J := J.val
    dim := J.property.1
    q := a.1.val - a.2.val
    outside := fun h => a.1.property.2.2 (by
      have hh := (floorSpace c.val J).add_mem h a.2.property
      rwa [sub_add_cancel] at hh)
    p := a.1.val
    s := 1
    inside := by rw [one_smul,sub_sub_cancel]; exact a.2.property
    n := n.val
    allowed := Or.inr ⟨rfl,line_ok c.property.1 ((lines c.val n.val).sub_mem
      a.1.property.1 (Submodule.mem_sup_left (floor_le _ _ a.2.property)))⟩ }
  ⟨u,c.property.2,plane_stable J,by
    change shift P (a.1.val - a.2.val) ∈ floorSpace c.val J
    rw [map_sub,a.1.property.2.1,zero_sub]
    exact (floorSpace _ _).neg_mem (shift_floor c.property.2 a.2.property),
    n.property,shift_zero.mp a.1.property.2.1⟩

def lowerPacket (a : Lower c.val n.val J) : Packet.Fixed P :=
  let u : Packet d := {
    C := c.val
    nz := c.property.1
    J := J.val
    dim := J.property.1
    q := a.2.val
    outside := a.2.property.2.1
    p := a.1.val
    s := 0
    inside := by rw [zero_smul,sub_zero]; exact a.1.property.1
    n := n.val
    allowed := Or.inl ⟨rfl,a.2.property.2.2.imp_right (vanish c.property.1).mpr⟩ }
  ⟨u,c.property.2,plane_stable J,a.2.property.1,n.property,shift_zero.mp a.1.property.2⟩

abbrev Choice (C n : Covec d) (J : Plane (drift P)) := Upper C n J ⊕ Lower C n J

def decorate (a : Choice c.val n.val J) := Sum.elim (upperPacket c n J) (lowerPacket c n J) a

theorem decorate_inj : Function.Injective (decorate c n J) := by
  intro a b h
  have hp := congrArg (fun u : Packet.Fixed P => u.val.p) h
  have hq := congrArg (fun u : Packet.Fixed P => u.val.q) h
  have hs := congrArg (fun u : Packet.Fixed P => u.val.s) h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change a.1.val = b.1.val at hp
      change a.1.val - a.2.val = b.1.val - b.2.val at hq
      rw [hp] at hq
      exact congrArg Sum.inl (Prod.ext (Subtype.ext hp) (Subtype.ext (sub_right_injective hq)))
    | inr b => exact (one_ne_zero hs).elim
  | inr a =>
    cases b with
    | inl b => exact (zero_ne_one hs).elim
    | inr b => exact congrArg Sum.inr (Prod.ext (Subtype.ext hp) (Subtype.ext hq))

abbrev Data (P : BasisChange d) :=
  Σ c : Character P, Σ n : Mark P c.val, Σ J : Plane (drift P), Choice c.val n.val J

def realize (a : Data P) : Packet.Fixed P := decorate a.1 a.2.1 a.2.2.1 a.2.2.2

end Gruppen2048.Binary.Fourth.Flat.Incidence
