module

public import Gruppen2048.LayerOrbExample

/-! Die Stabilisatoren der sechs Rahmen mit dim T = 3.
Der untere Teil des Basiswechsels bleibt frei. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Wide Third.Wide.Three Orb

theorem Orb.stab_blocks {d e h k r n : ℕ} {I : Type} {E : Split d r n}
    {a : Frame d e h k} {u : I → First r} {xs : List I}
    (D : BlockData a.1.s E u) (hu : Supported E a.1.s)
    (ht : ∀ i, Link a a (rep E u i) ↔ i ∈ xs) (P : First d) :
    P ∈ stab a ↔ ∃ i ∈ xs, ∀ x, (E (P x)).1 = u i (E x).1 := by
  constructor
  · intro hp
    have hl : Link a a P := hp
    have he : P ∈ Third.Wide.parent a.1.s := by
      obtain ⟨Q,_,_,hg,_,_⟩ := hl
      exact (middle_match_iff _ _ _).mpr ⟨Q,hg.quad_eq⟩
    obtain ⟨i,hi⟩ := (D.iff P).mp he
    exact ⟨i,(ht i).mp (hu.link (P := P) (fun x => by rw [hi,rep,block_apply]) hl),hi⟩
  · rintro ⟨i,h,hi⟩
    exact hu.link (R := P) (fun x => by rw [hi,rep,block_apply]) ((ht i).mpr h)

namespace Pilot5222

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem block6 : BlockData F6.s (coords 2 3) small :=
  blockSmall (n := 3) shared6 (fun _ => rfl) (fun _ => rfl)

theorem supported6 : Supported (coords 2 3) F6.s :=
  Third.Support.upper_ok (r := 2) (n := 3) (s := F6.s) places_good5
    (rs := [1,2]) (orbSolveRows 6) (by decide +kernel)

def orbP6 (i : Fin 2) := bitMap 5 (Three.columns 2 3 (qcols (keep i)) (Third.Support.units 3) 0)
def orbQ6 (i : Fin 2) := bitMap 2 (qcols (keep i))

theorem orbRep6 (i : Fin 2) : (rep (coords 2 3) small i).toLinearMap = orbP6 i :=
  bitMap_as_linear (rep_columns (u := small) (i := i) (encQ (keep i)))

theorem orbQuad6 (i : Fin 2) (x : Vec 5) :
    orbQ6 i (quad F6.s x) = quad F6.s (orbP6 i x) := by
  let P := rep (coords 2 3) small i
  have hq : (small i).toLinearMap = orbQ6 i := bitMap_as_linear (encQ (keep i))
  rw [← orbRep6,← hq]
  obtain ⟨hl,hw⟩ := moveSmall (n := 3) shared6 (fun _ => rfl) (fun _ => rfl) i P
    (fun z => congrArg Prod.fst (block_apply _ _ _ _ z))
  change small i (quad F6.s x) = quad F6.s (P x)
  rw [shared6.quad_eq,shared6.quad_eq,map_smul,hl,hw]

def gen6 : Inputs 2 := ![[(0, 2, 2)],[(0, 1, 2)]]

theorem orbActive6 (i : Fin 2) :
    Link F6.frame F6.frame (rep (coords 2 3) small i) ↔ i ∈ [0, 1] := by
  have hw : (low F6.frame.1).Basis gen6 := by decide +kernel
  have ht : ∀ i, Test3 F6.frame.1 F6.frame.1 (orbP6 i) (orbQ6 i) gen6 ↔ i ∈ [0, 1] := by
    decide +kernel
  exact (orbLower 6 _).trans ((test3 (A := F6.frame.1) (B := F6.frame.1)
    (P := rep (coords 2 3) small i) (p := orbP6 i) (Q := orbQ6 i)
    (orbRep6 i) (orbQuad6 i) hw).trans (ht i))

theorem orbOrder6 : Nat.card (stab F6.frame) = 21504 := by
  rw [upper_block_order (a := F6.frame) block6 supported6,
    count_indices [0, 1] (by decide +kernel) orbActive6]
  decide +kernel


theorem orbStab6 (P : First 5) :
    P ∈ stab F6.frame ↔ ∃ i ∈ [0, 1], ∀ x,
      (coords 2 3 (P x)).1 = small i (coords 2 3 x).1 :=
  stab_blocks (a := F6.frame) block6 supported6 orbActive6 P


def gen7 : Inputs 2 := ![[(0, 1, 2)],[(1, 0, 0)]]

theorem orbActive7 (i : Fin 2) :
    Link F7.frame F7.frame (rep (coords 2 3) small i) ↔ i ∈ [0] := by
  have hw : (low F7.frame.1).Basis gen7 := by decide +kernel
  have ht : ∀ i, Test3 F7.frame.1 F7.frame.1 (orbP6 i) (orbQ6 i) gen7 ↔ i ∈ [0] := by
    decide +kernel
  exact (orbLower 7 _).trans ((test3 (A := F7.frame.1) (B := F7.frame.1)
    (P := rep (coords 2 3) small i) (p := orbP6 i) (Q := orbQ6 i)
    (orbRep6 i) (orbQuad6 i) hw).trans (ht i))

theorem orbOrder7 : Nat.card (stab F7.frame) = 10752 := by
  rw [upper_block_order (a := F7.frame) block6 supported6,
    count_indices [0] (by decide +kernel) orbActive7]
  decide +kernel


theorem orbStab7 (P : First 5) :
    P ∈ stab F7.frame ↔ ∃ i ∈ [0], ∀ x,
      (coords 2 3 (P x)).1 = small i (coords 2 3 x).1 :=
  stab_blocks (a := F7.frame) block6 supported6 orbActive7 P


def gen8 : Inputs 2 := ![[(0, 2, 2)],[(0, 1, 2)]]

theorem orbActive8 (i : Fin 2) :
    Link F8.frame F8.frame (rep (coords 2 3) small i) ↔ i ∈ [0] := by
  have hw : (low F8.frame.1).Basis gen8 := by decide +kernel
  have ht : ∀ i, Test3 F8.frame.1 F8.frame.1 (orbP6 i) (orbQ6 i) gen8 ↔ i ∈ [0] := by
    decide +kernel
  exact (orbLower 8 _).trans ((test3 (A := F8.frame.1) (B := F8.frame.1)
    (P := rep (coords 2 3) small i) (p := orbP6 i) (Q := orbQ6 i)
    (orbRep6 i) (orbQuad6 i) hw).trans (ht i))

theorem orbOrder8 : Nat.card (stab F8.frame) = 10752 := by
  rw [upper_block_order (a := F8.frame) block6 supported6,
    count_indices [0] (by decide +kernel) orbActive8]
  decide +kernel


theorem orbStab8 (P : First 5) :
    P ∈ stab F8.frame ↔ ∃ i ∈ [0], ∀ x,
      (coords 2 3 (P x)).1 = small i (coords 2 3 x).1 :=
  stab_blocks (a := F8.frame) block6 supported6 orbActive8 P


def gen9 : Inputs 2 := ![[(0, 1, 2)],[(1, 0, 0)]]

theorem orbActive9 (i : Fin 2) :
    Link F9.frame F9.frame (rep (coords 2 3) small i) ↔ i ∈ [0, 1] := by
  have hw : (low F9.frame.1).Basis gen9 := by decide +kernel
  have ht : ∀ i, Test3 F9.frame.1 F9.frame.1 (orbP6 i) (orbQ6 i) gen9 ↔ i ∈ [0, 1] := by
    decide +kernel
  exact (orbLower 9 _).trans ((test3 (A := F9.frame.1) (B := F9.frame.1)
    (P := rep (coords 2 3) small i) (p := orbP6 i) (Q := orbQ6 i)
    (orbRep6 i) (orbQuad6 i) hw).trans (ht i))

theorem orbOrder9 : Nat.card (stab F9.frame) = 21504 := by
  rw [upper_block_order (a := F9.frame) block6 supported6,
    count_indices [0, 1] (by decide +kernel) orbActive9]
  decide +kernel


theorem orbStab9 (P : First 5) :
    P ∈ stab F9.frame ↔ ∃ i ∈ [0, 1], ∀ x,
      (coords 2 3 (P x)).1 = small i (coords 2 3 x).1 :=
  stab_blocks (a := F9.frame) block6 supported6 orbActive9 P


theorem orbStab10 (P : First 5) :
    P ∈ stab F10.frame ↔ ∃ i ∈ [0, 1], ∀ x,
      (coords 3 2 (P x)).1 = upper i (coords 3 2 x).1 :=
  stab_blocks (a := F10.frame) block10 supported10 orbActive10 P


theorem orbStab11 (P : First 5) :
    P ∈ stab F11.frame ↔ ∃ i ∈ [0, 2], ∀ x,
      (coords 3 2 (P x)).1 = upper i (coords 3 2 x).1 :=
  stab_blocks (a := F11.frame) block10 supported10 orbActive11 P

#print axioms orbStab6
#print axioms orbStab7
#print axioms orbStab8
#print axioms orbStab9
#print axioms orbStab10
#print axioms orbStab11
#print axioms orbOrder6
#print axioms orbOrder7
#print axioms orbOrder8
#print axioms orbOrder9

end Pilot5222
end Gruppen2048.Binary.Fourth.Layer
