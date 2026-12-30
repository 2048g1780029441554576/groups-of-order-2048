module

public import Gruppen2048.CubicWideStable

/-! Read the linear fixed-point counts of the invariant quotients. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

open Pairing Three

set_option maxHeartbeats 300000

def redS (i : Fin 7) := (projCols i).take 2

def redB (bs : List (List ℕ)) (i : Fin 7) :=
  bs.map (List.map (applyBits (projCols i)))

def oneTest (k : Fin 6) (rs : List ℕ) (bs : List (List ℕ)) (i : Fin 7) : List Test :=
  if hm : markers k i < 6 then
    [(qcols ⟨_,hm⟩,motions 7 2 2 28 places7 rs (redS i) (redB bs i))]
  else []

def tests (k : Fin 6) (rs : List ℕ) (bs : List (List ℕ)) : List Test :=
  (List.ofFn (oneTest k rs bs)).flatten

variable {s : Family 7 2} (R : Shared s) (k : Fin 6) (P : First 7)
  {rs ts : List ℕ} {bs : List (List ℕ)}
  (hl : ∀ x, R.l (P x) = R.l x) (hw : ∀ x, R.w (P x) = Three.middle k (R.w x))
  (hr : SolveRows places_good7 s rs)
  (hs : ∀ i, SolutionColumns (slice R i) (redS i) (redB bs i)) (ht : Encodes P ts)

include hl hw hr hs ht

theorem oneScore (i : Fin 7) :
    score (slice R i) P = ((oneTest k rs bs i).map (trial (transpose 7 ts))).sum := by
  rw [oneTest]
  split
  next hm =>
    let g : (slice R i).stabilizer := ⟨_,accepts R P k hl hw i hm⟩
    have hP : (g⁻¹).val.1 = P := inv_inv P
    rw [← hP,score_eq,← Datum.fixed_pow,MulAction.fixedBy_inv,Datum.fixed_pow,
      List.map_singleton,List.sum_singleton]
    exact Shared.term_eq (A := slice R i) R (by decide) g places_good7 hr (hs i)
      (transpose_dual ht) (encQ _)
  next hm =>
    rw [rejects R P k hl hw i hm]
    rfl

theorem manyScore (hd : Module.finrank F (solveSpace s) = 3) (hp : P ∈ parent s) :
    parentScore 2 ⟨P,hp⟩ = ((tests k rs bs).map (trial (transpose 7 ts))).sum := by
  rw [seven R hd,tests,List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => oneScore R k P hl hw hr hs ht i

#print axioms manyScore

end Gruppen2048.Binary.Third.Wide.Two
