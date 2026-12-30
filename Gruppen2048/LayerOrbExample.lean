module

public import Gruppen2048.LayerOrbTest
public import Gruppen2048.LayerOrbLift
public import Gruppen2048.CubicSupportOrbit

/-! Reale Probe beider Richtungen von test3. Die beiden Rahmen haben
dieselbe Ebene E und verschiedene Stabilisatoren derselben Ordnung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing Third.Wide Third.Wide.Three

theorem rep_columns {r n : ℕ} {I : Type} {u : I → First r} {i : I} {cs : List ℕ}
    (hu : Encodes (u i) cs) :
    Encodes (rep (coords r n) u i) (Three.columns r n cs (Third.Support.units n) 0) := by
  have he := columns_ok hu (Third.Support.units_ok n) 0
  rwa [show lowerOf r n 0 = 0 by rw [lowerOf,unpack_zero,map_zero]] at he

theorem count_indices {m : ℕ} {p : Fin m → Prop} (xs : List (Fin m)) (hn : xs.Nodup)
    (he : ∀ i, p i ↔ i ∈ xs) : Nat.card {i // p i} = xs.length := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight he),Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hh : (Finset.univ.filter (fun i => i ∈ xs)) = xs.toFinset := by ext; simp
  rw [hh,List.toFinset_card_of_nodup hn]

end Gruppen2048.Binary.Fourth.Layer.Orb

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Wide Third.Wide.Three Orb

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem block10 : BlockData F10.s (coords 3 2) upper :=
  blockUpper (n := 2) shared10 (fun _ => rfl) (fun _ => rfl)

theorem supported10 : Supported (coords 3 2) F10.s :=
  Third.Support.upper_ok (r := 3) (n := 2) (s := F10.s) places_good5 (rs := [2,4]) (orbSolveRows 10) (by decide +kernel)

def orbP10 (i : Fin 6) := bitMap 5 (Three.columns 3 2 (acols i) (Third.Support.units 2) 0)
def orbQ10 (i : Fin 6) := bitMap 2 (qcols i)

theorem orbQuad10 (i : Fin 6) (x : Vec 5) :
    orbQ10 i (quad F10.s x) = quad F10.s (orbP10 i x) := by
  let P := rep (coords 3 2) upper i
  have hp : P.toLinearMap = orbP10 i := bitMap_as_linear (rep_columns (encA i))
  have hq : (Three.middle i).toLinearMap = orbQ10 i := bitMap_as_linear (encQ i)
  rw [← hp,← hq]
  obtain ⟨hl,hw⟩ := moveUpper (n := 2) shared10 (fun _ => rfl) (fun _ => rfl) i P
    (fun z => congrArg Prod.fst (block_apply _ _ _ _ z))
  change Three.middle i (quad F10.s x) = quad F10.s (P x)
  rw [shared10.quad_eq,shared10.quad_eq,map_smul,hl,hw]

def gen10 : Inputs 2 := ![[(0,1,2)],[(0,1,1)]]
def gen11 : Inputs 2 := ![[(0,1,1)],[(0,2,2)]]

theorem orbActive10 (i : Fin 6) :
    Link F10.frame F10.frame (rep (coords 3 2) upper i) ↔ i ∈ [0,1] := by
  have hw : (low F10.frame.1).Basis gen10 := by decide +kernel
  have ht : ∀ i, Test3 F10.frame.1 F10.frame.1 (orbP10 i) (orbQ10 i) gen10 ↔ i ∈ [0,1] := by
    decide +kernel
  exact (orbLower 10 _).trans ((test3 (A := F10.frame.1) (B := F10.frame.1)
    (P := rep (coords 3 2) upper i) (p := orbP10 i) (Q := orbQ10 i)
    (bitMap_as_linear (rep_columns (encA i))) (orbQuad10 i) hw).trans (ht i))

theorem orbActive11 (i : Fin 6) :
    Link F11.frame F11.frame (rep (coords 3 2) upper i) ↔ i ∈ [0,2] := by
  have hw : (low F11.frame.1).Basis gen11 := by decide +kernel
  have ht : ∀ i, Test3 F11.frame.1 F11.frame.1 (orbP10 i) (orbQ10 i) gen11 ↔ i ∈ [0,2] := by
    decide +kernel
  exact (orbLower 11 _).trans ((test3 (A := F11.frame.1) (B := F11.frame.1)
    (P := rep (coords 3 2) upper i) (p := orbP10 i) (Q := orbQ10 i)
    (bitMap_as_linear (rep_columns (encA i))) (orbQuad10 i) hw).trans (ht i))

theorem orbOrder10 : Nat.card (stab F10.frame) = 768 := by
  rw [upper_block_order (a := F10.frame) block10 supported10,
    count_indices [0,1] (by decide +kernel) orbActive10]
  decide +kernel

theorem orbOrder11 : Nat.card (stab F11.frame) = 768 := by
  rw [upper_block_order (a := F11.frame) block10 supported10,
    count_indices [0,2] (by decide +kernel) orbActive11]
  decide +kernel

#print axioms orbOrder10
#print axioms orbOrder11

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
