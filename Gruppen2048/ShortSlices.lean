module

public import Gruppen2048.ShortRules

/-! Die Hebungszeugen desselben Zählbelegs können in getrennten
Kernelaufrufen geprüft werden. Dies beschränkt den Platz für die Auswertung. -/
@[expose] public section

namespace Gruppen2048.PC.Mark.Slope

set_option Elab.async false
set_option maxHeartbeats 4000000

variable {rs : Code} {u : Plan} {gs gs' : Moves} {hs hs' : List Hint}
    {ms : List ℕ} {p : List ℕ} {n k i : ℕ} {d : Record}

theorem thinHints_append (hl : thinHints rs u ms gs hs = true)
    (hr : thinHints rs u ms gs' hs' = true) :
    thinHints rs u ms (gs ++ gs') (hs ++ hs') = true := by
  induction gs generalizing hs with
  | nil =>
    cases hs with
    | nil => exact hr
    | cons h hs => simp [thinHints] at hl
  | cons g gs ih =>
    cases hs with
    | nil => simp [thinHints] at hl
    | cons h hs =>
      rw [thinHints,Bool.and_eq_true] at hl
      exact Bool.and_eq_true_iff.mpr ⟨hl.1, ih hl.2⟩

def Record.chunk (a : Record) (r : Code) (s : Moves) (j : ℕ) : Bool :=
  thinHints r a.plan a.actions ((s.drop j).take 4) ((a.hints.drop j).take 4)

def Record.rest (a : Record) (r : Code) (s : Moves) (j : ℕ) : Bool :=
  thinHints r a.plan a.actions (s.drop j) (a.hints.drop j)

theorem Record.join (hc : d.chunk rs gs i = true)
    (ht : d.rest rs gs (i+4) = true) : d.rest rs gs i = true := by
  unfold chunk at hc
  unfold rest at ht ⊢
  rw [← List.drop_drop, ← List.drop_drop] at ht
  have hp := thinHints_append hc ht
  rw [List.take_append_drop,List.take_append_drop] at hp
  exact hp

def Record.frame (a : Record) (r : Code) (b c : ℕ) : Bool :=
  decide (r.length = b + 1) && directTerminal r b &&
  (reducedAxes r == a.plan.axes) && (layerMask b 1 r == a.plan.mask) &&
  a.plan.guided (a.hints.map Prod.fst) &&
  (a.plan.roots.map a.plan.colour == List.range c)

theorem Record.slicedCount (hm : Marked p rs gs) (hr : Ready p (growsLayer n 1) rs)
    (hpos : 0 < p.length) (a : Record) (hh : a.rest rs gs 0 = true)
    (hc : a.frame rs n k = true) : BlockSize p 1 [rs] k := by
  apply Record.thinCount hm hr hpos a
  simp only [frame,thin,Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨hc.1.1,hh⟩,hc.1.2⟩,hc.2⟩

end Gruppen2048.PC.Mark.Slope

namespace Gruppen2048.PC.ThreeFourTwoOne
open Mark Mark.Slope

def firstFrame (rs : Code) (d : Record) (vs : List ℕ) : Bool :=
  (reducedAxes rs == d.plan.axes) &&
  d.plan.guided (d.hints.map Prod.fst) &&
  (d.plan.roots.map d.plan.colour == List.range vs.length) && (d.plan.roots == vs)

theorem First.sliced {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {gs : Moves}
    {vs : List ℕ} (hm : Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (d : Record) (hv : viable rs t = d.plan.lines)
    (hh : d.rest rs gs 0 = true)
    (hc : firstFrame rs d vs = true) : First p t rs vs := by
  apply First.projected hm hr hpos d hv
  simp only [firstFrame,thinFirst,Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨⟨hc.1.1.1,hh⟩,hc.1.1.2⟩,hc.1.2⟩,hc.2⟩

end Gruppen2048.PC.ThreeFourTwoOne

#print axioms Gruppen2048.PC.Mark.Slope.Record.slicedCount
#print axioms Gruppen2048.PC.ThreeFourTwoOne.First.sliced
