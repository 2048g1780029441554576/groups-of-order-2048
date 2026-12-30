module

public import Gruppen2048.LayerFrames5222
public import Gruppen2048.LayerPlanes
public import Gruppen2048.CubicWideSeparate

/-! Die Signatur der mittleren Ebene und die beiden Nullstellenzahlen
der dritten Stufe trennen die zwölf Rahmen bereits vor der Kopplung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Wide Third.Pairing

namespace Orb

variable {d e h k m : ℕ} {ps : Places} {A B : Datum d e h}

noncomputable def middleSig (s : Family d e) : ℕ × ℕ :=
  (Module.finrank F (solveSpace s), collisions s)

theorem middleSig_move {s t : Family d e} (P : First d)
    (hp : movedSpace P (middleSpace s) = middleSpace t) : middleSig s = middleSig t :=
  Prod.ext (solve_finrank_middle P hp) (collisions_eq P hp)

theorem middleSig_rows (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) :
    middleSig s = signature d ps (solveTable d ps) rs :=
  Prod.ext (solve_finrank_dim hp hr) (collisions_compute hp hr)

def zeros (A : Datum d e h) : ℕ × ℕ :=
  (∑ w : Vec e, if A.S w = 0 then 1 else 0,
    ∑ x : Vec d, ∑ w : Vec e, if A.B x w = 0 then 1 else 0)

def zerosBits (A : Datum d e h) : ℕ × ℕ :=
  (((List.range (2^e)).map fun w => if ∀ j, A.S (unpack e w) j = 0 then 1 else 0).sum,
    ((List.range (2^d)).map fun x => ((List.range (2^e)).map fun w =>
      if ∀ j, A.B (unpack d x) (unpack e w) j = 0 then 1 else 0).sum).sum)

theorem zeros_eq (A : Datum d e h) : zeros A = zerosBits A := by
  have he (v : Vec h) : v = 0 ↔ ∀ j, v j = 0 := funext_iff
  unfold zeros zerosBits
  rw [unpack_sum,unpack_sum]
  simp only [unpack_sum,he]

theorem zeros_move {P : First d} {Q : First e} {Z : First h}
    (p : A.Admits B (P,Q,Z)) : zeros A = zeros B := by
  have hs : ∀ w, Z (A.S w) = B.S (Q w) := p.square_eq
  have hb : ∀ x w, Z (A.B x w) = B.B (P x) (Q w) := p.action_eq
  have hz : ∀ z, Z z = 0 ↔ z = 0 := fun _ => map_eq_zero_iff Z Z.injective
  apply Prod.ext
  · change (∑ w, if A.S w = 0 then 1 else 0 : ℕ) = ∑ w, if B.S w = 0 then 1 else 0
    rw [← Q.toEquiv.sum_comp (fun w => if B.S w = 0 then 1 else 0)]
    refine Finset.sum_congr rfl fun w _ => ?_
    change _ = if B.S (Q w) = 0 then 1 else 0
    simp only [← hs,hz]
  · change (∑ x, ∑ w, if A.B x w = 0 then 1 else 0 : ℕ) =
      ∑ x, ∑ w, if B.B x w = 0 then 1 else 0
    rw [← P.toEquiv.sum_comp (fun x => ∑ w, if B.B x w = 0 then 1 else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Q.toEquiv.sum_comp (fun w => if B.B (P.toEquiv x) w = 0 then 1 else 0)]
    refine Finset.sum_congr rfl fun w _ => ?_
    change _ = if B.B (P x) (Q w) = 0 then 1 else 0
    simp only [← hb,hz]

theorem invariant {a b : Frame d e h k} {P : First d} (p : Link a b P) :
    (middleSig a.1.s, zeros a.1) = (middleSig b.1.s, zeros b.1) := by
  obtain ⟨Q,Z,_,hg,_,_⟩ := p
  exact Prod.ext (middleSig_move P ((middle_match_iff _ _ _).mpr ⟨Q,hg.quad_eq⟩)) (zeros_move hg)

end Orb

namespace Pilot5222
open Orb

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def orbRows : Fin 12 → List ℕ := ![
  [1,32],[1,34],[34,516],[1,64],[34,4],[2,1024],
  [1,2],[1,2],[1,2],[1,2],[2,4],[2,4]]

theorem orbSolveRows (i : Fin 12) : SolveRows places_good5 (table i).1.s (orbRows i) := by
  have hh : ∀ j, SolveRows places_good5 (table j).1.s (orbRows j) := by
    unfold SolveRows
    decide +kernel
  exact hh i

def orbMiddle : Fin 12 → ℕ × ℕ := ![
  (2,704),(2,832),(2,8048),(2,1904),(2,4224),(2,5908),
  (3,4224),(3,4224),(3,4224),(3,4224),(3,8048),(3,8048)]

theorem orbMiddle_eq (i : Fin 12) : middleSig (table i).1.s = orbMiddle i := by
  have ht : ∀ j, signature 5 places5 (solveTable 5 places5) (orbRows j) = orbMiddle j := by
    decide +kernel
  exact (middleSig_rows _ (orbSolveRows i)).trans (ht i)

def orbZeros : Fin 12 → ℕ × ℕ := ![
  (1,128),(1,96),(1,80),(1,96),(1,72),(1,72),
  (1,72),(1,96),(2,72),(2,80),(1,72),(2,64)]

theorem orbZeros_eq (i : Fin 12) : zeros (table i).1 = orbZeros i := by
  have ht : ∀ j, zerosBits (table j).1 = orbZeros j := by decide +kernel
  exact (zeros_eq _).trans (ht i)

theorem orbSeparated : Separated a := by
  have inj : ∀ i j, (orbMiddle i,orbZeros i) = (orbMiddle j,orbZeros j) → i = j := by
    decide +kernel
  intro i j P hp
  have he := invariant (a := table ⟨i.val,i.isLt⟩) (b := table ⟨j.val,j.isLt⟩) hp
  rw [orbMiddle_eq,orbMiddle_eq,orbZeros_eq,orbZeros_eq] at he
  exact Fin.ext (congrArg Fin.val (inj _ _ he))

#print axioms orbSeparated

end Pilot5222
end Gruppen2048.Binary.Fourth.Layer
