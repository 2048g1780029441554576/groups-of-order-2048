module

public import Gruppen2048.CubicSmallLocal

/-! Count the stable quotients with separate witnesses for their lifts. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Local

open Pairing Wide Wide.Three Support Charts

variable {d n e t h z : ℕ} {s : Family d e} {ps : Places} {rs inv : List ℕ}
    {P : First d} {Q : First e} {Y : First t} {D : Codes} {tab : ℕ → ℕ × ℕ}
    {p : Chart} {R : Ticket} {L : List Chart}

theorem unstable (M : Setup s t D tab) (hu : p.Good t h)
    (ha : Acts s M.T.S M.T.B P Q Y) {ys : List ℕ} (hy : Encodes Y ys)
    (hn : ¬p.stable ys = true) : score (Chart.model M.T hu) P = 0 := by
  obtain ⟨hq,hS,hB⟩ := ha
  refine score_zero _ _ ?_
  rintro ⟨⟨⟨R,Q',Z⟩,hg⟩,he⟩
  change (Chart.model M.T hu).Admits (Chart.model M.T hu) (R,Q',Z) at hg
  change R = P at he
  subst R
  have hQ := middle_match_unique s s P Q Q' hq hg.quad_eq
  subst Q'
  have hz : Z.toLinearMap.comp (p.proj t h) = (p.proj t h).comp Y.toLinearMap := by
    apply solve_values_ext M.T.full
    · intro v
      change Z (p.proj t h (M.T.S v)) = p.proj t h (Y (M.T.S v))
      rw [hS]
      exact hg.square_eq v
    · intro x v
      change Z (p.proj t h (M.T.B x v)) = p.proj t h (Y (M.T.B x v))
      rw [hB]
      exact hg.action_eq x v
  exact hn (Chart.stable_of_intertwines hu hy Z (fun v => LinearMap.congr_fun hz v))

def ready (d e t n : ℕ) (ps : Places) (rs inv : List ℕ) (R : Ticket) :=
  baseOk d e t n ps (solveTable d ps) rs R.codes R.table &&
  matOk d R.move.pc && matOk e R.move.qc && matOk t R.move.yc &&
  inverseOk d R.move.pc inv && graded d e ps rs R.codes R.move

def check (d e h : ℕ) (ps : Places) (rs : List ℕ) (R : Ticket) (L : List Chart)
    (w : List ℕ → Lift) :=
  L.all fun p => !p.stable R.move.yc || good d e h ps rs R p (w p.cols)

def value (d e h n : ℕ) (ps : Places) (rs inv : List ℕ) (R : Ticket) (L : List Chart) :=
  (L.map fun p => if p.stable R.move.yc then linearValue (h*n)
    (differences h n ps (transpose d inv) (p.candidate R.move.yc) ++
      Chart.motion d e h n ps rs R.codes p) else 0).sum

theorem certified (hp : GoodPlaces d n ps) (hc : complete t h L = true)
    (w : List ℕ → Lift) (ht : ready d e t n ps rs inv R = true)
    (hk : check d e h ps rs R L w = true) (hv : value d e h n ps rs inv R L = z) :
    Verified hp e h rs R z := by
  intro s hr
  simp only [ready,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hb,hp'⟩,hq⟩,hy⟩,hi⟩,hm⟩ := ht
  obtain ⟨M⟩ := setup hp hr R.codes R.table hb
  have hP := mat_ok hp'
  have hQ := mat_ok hq
  have hY := mat_ok hy
  have ha := acts hp hr M hP hQ hY hm
  have hd := transpose_dual (inverse_ok hP hi)
  rw [inv_inv] at hd
  refine ⟨⟨_,(parent_iff s _).mpr ⟨_,ha.1⟩⟩,hP,?_⟩
  rw [← hv,value]
  refine score_sum M.T hc _ _ fun p hmem hu => ?_
  split
  next hs =>
    have hh := List.all_eq_true.mp hk p hmem
    simp only [hs,Bool.not_true,Bool.false_or] at hh
    exact local_score hp hr M hu hP hQ hY hd hs (w p.cols) hh
  next hn => exact unstable M hu ha hY hn

#print axioms certified

end Gruppen2048.Binary.Third.Small.Local
