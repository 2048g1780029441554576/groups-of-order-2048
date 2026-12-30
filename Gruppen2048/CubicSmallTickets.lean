module

public import Gruppen2048.CubicSmallClasses

/-! A class may use its own square table. Descending the universal
fixed point gives a linear rank on every invariant quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Wide.Three Support

variable {d e n t h : ℕ} {s : Family d e} {ps : Places} {rs : List ℕ}

structure Ticket where
  codes : Codes
  table : ℕ
  move : Move
  inverse : List ℕ
  steps : List (List (List ℕ))

namespace Ticket

variable (R : Ticket)

def cls : Cls := ⟨R.move.pc, R.steps⟩

def ready (d e t n : ℕ) (ps : Places) (rs : List ℕ) : Bool :=
  baseOk d e t n ps (solveTable d ps) rs R.codes R.table &&
  matOk d R.move.pc && matOk e R.move.qc && matOk t R.move.yc &&
  inverseOk t R.move.yc R.inverse &&
  moveOk R.codes d e t rs (tabAt e t R.table)
    (coeffWords ps (transpose d R.move.pc)) R.move

theorem realize (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs)
    (hx : R.ready d e t n ps rs = true) :
    ∃ (M : Setup s t R.codes (tabAt e t R.table)) (P : First d) (Y : First t),
      M.Good P Y ∧ Encodes P R.move.pc ∧ Encodes Y⁻¹ R.inverse := by
  simp only [ready,Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨hb,hp'⟩,hq⟩,hy⟩,hi⟩,hm⟩ := hx
  obtain ⟨M⟩ := setup hp hr R.codes R.table hb
  obtain ⟨hf,ha⟩ := moveOk_sound hp hr M.u M.over M.mat _ M.tab_eq R.move
    (mat_ok hp') (mat_ok hq) (mat_ok hy) hm
  exact ⟨M,_,_,⟨hf,_,ha⟩,mat_ok hp',inverse_ok (mat_ok hy) hi⟩

def value (d e h n : ℕ) (ps : Places) (rs : List ℕ) (L : List Charts.Chart) : ℕ :=
  (L.map fun p => if p.stable R.inverse then linearValue (h*n)
    (differences h n ps (transpose d R.move.pc) (p.candidate R.inverse) ++
      Charts.Chart.motion d e h n ps rs R.codes p) else 0).sum

theorem value_eq (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs)
    (hx : R.ready d e t n ps rs = true)
    {L : List Charts.Chart} (hc : Charts.complete t h L = true) :
    ∃ P : parent s, Encodes P.val R.cls.as ∧ parentScore h P = R.value d e h n ps rs L := by
  obtain ⟨M,P,Y,hg,hP,hY⟩ := R.realize hp hr hx
  refine ⟨⟨P,hg.parent⟩,hP,?_⟩
  rw [← parentScore_inv]
  exact Charts.score_sum M.T hc _ _ fun _ _ ht =>
    Charts.Chart.score_eq_value M ht hp hr (Charts.inv_good M hg) (transpose_dual hP) hY

#print axioms value_eq

end Ticket

end Gruppen2048.Binary.Third.Small
