module

public import Gruppen2048.LayerOrbColumns
public import Gruppen2048.LayerOrbSheet
public import Gruppen2048.CubicSupportOrbit

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing Orb

abbrev GoodC (b : Frame 5 2 2 2) (q : Vec 5 → Vec 2) (x : OrbRow) :=
  GoodMatrix 5 x.1 ∧ Orb.Column b.1 q x.1 x.2.1 x.2.2.1 ∧
  (high b).Check (high b) (bitMap 5 x.1) (bitMap 2 x.2.2.1) (bitMap 2 x.2.2.2)

def HasC (b : Frame 5 2 2 2) (x : OrbRow) : Prop :=
  ∃ (P : First 5) (Q Z U : First 2), Encodes P x.1 ∧
    Q.toLinearMap = bitMap 2 x.2.1 ∧ Z.toLinearMap = bitMap 2 x.2.2.1 ∧
    U.toLinearMap = bitMap 2 x.2.2.2 ∧ b.1.Admits b.1 (P,Q,Z) ∧
    (∀ z, U (b.2.T z) = b.2.T (Z z)) ∧ ∀ v z, U (b.2.C v z) = b.2.C (P v) (Z z)

theorem goodC_ok {b : Frame 5 2 2 2} {q : Vec 5 → Vec 2}
    (hq : ∀ x, quad b.1.s x = q x) {x : OrbRow} (hc : GoodC b q x) : HasC b x := by
  obtain ⟨hm,hc,ht⟩ := hc
  obtain ⟨P,hP⟩ := exists_basis hm
  have he : ∀ v, bitMap 2 x.2.1 (quad b.1.s v) = quad b.1.s (bitMap 5 x.1 v) := by
    intro v
    obtain ⟨i,rfl⟩ := (unpack_bijective 5).surjective v
    rw [hq,hq,bitMap_eq hP,← hP.apply]
    exact funext (hc.1 i)
  obtain ⟨Q,Z,hg,hQ,hZ⟩ := admit_columns (A := b.1) (B := b.1) (bitMap_as_linear hP) he hc.2
  rw [← hZ,← bitMap_as_linear hP] at ht
  have hu := (Ops.maps_iff ..).mpr ht
  exact ⟨P,Q,Z,LinearEquiv.ofBijective _ (hu.bijective P.surjective Z.surjective),
    hP,hQ,hZ,rfl,hg,hu.1,hu.2⟩

theorem HasC.stabilizes {b : Frame 5 2 2 2} {x : OrbRow} (h : HasC b x) :
    Third.Support.pick 5 x.1 ∈ stab b := by
  obtain ⟨P,Q,Z,U,hP,_,_,_,ha,ht,hc⟩ := h
  rw [Third.Support.pick_eq hP]
  exact ⟨Q,Z,Orb.mult U,ha,fun z => congrArg Multiplicative.ofAdd (ht z),
    fun v z => congrArg Multiplicative.ofAdd (hc v z)⟩

set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem orbHas0 : ∀ x ∈ orbRowsC0, HasC F0.frame x := by
  have hh : ∀ x ∈ orbRowsC0, GoodC F0.frame (fun v => Sparse.ev F0.rows v v) x := by
    decide +kernel
  exact fun x hx => goodC_ok (b := F0.frame) (x := x) (q := fun v => Sparse.ev F0.rows v v) (fun v => F0.cr v v) (hh x hx)

#print axioms orbHas0
#print axioms HasC.stabilizes

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
