module

public import Gruppen2048.ShortProject
public import Gruppen2048.Pc422BaseSlopes
public import Gruppen2048.Pc3421Layer

/-! Die Hebungsprobe dient zugleich als Relationsprobe des Grundcodes. -/

@[expose] public section

namespace Gruppen2048.PC.Mark.Slope

set_option Elab.async false
set_option maxHeartbeats 4000000

variable {G : Type} [Group G] {xs : List G} {rs : Code} {u : Plan}
    {gs : Moves} {ms : List ℕ} {p : List ℕ} {n k j : ℕ} {t : Code → ℕ → Bool}
    {g pre ws : Images} {qs : List LinePair} {ds : List ℕ}

theorem projected_rule (hp : Presents rs xs) (hb : Bounded rs)
    (he : Plane.normalCols rs = u.axes)
    (hg : preCheck rs g pre = true)
    (hm : parallelCheck rs g ws qs = true)
    (hc : u.checked j qs ds = true) : Rule rs u g j :=
  Rule.of_check hp hb he (packed_quick ⟨G,_,xs,hp⟩ hb (parallelCheck_sound hm) hg)
    (parallelCheck_sound hm) hc

theorem projected_action (hp : Presents rs xs) (hb : Bounded rs)
    (he : Plane.normalCols rs = u.axes)
    (hg : preCheck rs g pre = true)
    (hm : parallelCheck rs g ws qs = true)
    (hc : u.checked j qs ds = true) :
    Rule rs u g j ∧ LineAction rs g (pairSums qs) :=
  rule_and_action hp hb he (packed_quick ⟨G,_,xs,hp⟩ hb (parallelCheck_sound hm) hg)
    (parallelCheck_sound hm) hc

def thinHint (rs : Code) (u : Plan) (ms : List ℕ) (g : Images) (h : Hint) : Bool :=
  match ms[h.1]? with
  | none => false
  | some v =>
    let q := columns u v
    preCheck rs g (fields rs.length rs.length h.2.1) &&
      parallelCheck rs g (witnesses rs q.1 h.2.2) q.1 &&
      u.checked h.1 q.1 q.2

def thinHints (rs : Code) (u : Plan) (ms : List ℕ) : Moves → List Hint → Bool
  | [], [] => true
  | g :: gs, h :: hs => thinHint rs u ms g h && thinHints rs u ms gs hs
  | _, _ => false

theorem thin_sound (hr : Realizes rs) (hb : Bounded rs) {hs : List Hint}
    (ht : thinHints rs u ms gs hs = true) : testHints rs u ms gs hs = true := by
  induction gs generalizing hs with
  | nil => cases hs <;> exact ht
  | cons g gs ih =>
    cases hs with
    | nil => exact ht
    | cons h hs =>
      rw [thinHints,Bool.and_eq_true] at ht
      rw [testHints,Bool.and_eq_true]
      refine ⟨?_,ih ht.2⟩
      have hh := ht.1
      unfold thinHint at hh
      unfold testHint
      cases he : ms[h.1]? <;> simp only [he,Bool.and_eq_true] at hh ⊢
      · exact hh
      · exact ⟨⟨packed_quick hr hb (parallelCheck_sound hh.1.2) hh.1.1, hh.1.2⟩,hh.2⟩

def Record.thin (d : Record) (rs : Code) (gs : Moves) (n k : ℕ) : Bool :=
  decide (rs.length = n + 1) && directTerminal rs n &&
  (reducedAxes rs == d.plan.axes) && (layerMask n 1 rs == d.plan.mask) &&
  thinHints rs d.plan d.actions gs d.hints &&
  d.plan.guided (d.hints.map Prod.fst) &&
  (d.plan.roots.map d.plan.colour == List.range k)

theorem Record.thinCount (hm : Marked p rs gs) (hr : Ready p (growsLayer n 1) rs)
    (hpos : 0 < p.length) (d : Record) (hc : d.thin rs gs n k = true) :
    BlockSize p 1 [rs] k := by
  obtain ⟨H,_,_,ys,hp⟩ := hm.sound
  apply Record.count hm hr hpos d
  simp only [thin,valid,Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨hc.1.1.1,thin_sound ⟨H,_,ys,hp⟩ hr.1 hc.1.1.2⟩,hc.1.2⟩,hc.2⟩

end Gruppen2048.PC.Mark.Slope

namespace Gruppen2048.PC.ThreeFourTwoOne
open Mark Mark.Slope

def thinFirst (rs : Code) (gs : Moves) (d : Record) (vs : List ℕ) : Bool :=
  (reducedAxes rs == d.plan.axes) &&
  thinHints rs d.plan d.actions gs d.hints &&
  d.plan.guided (d.hints.map Prod.fst) &&
  (d.plan.roots.map d.plan.colour == List.range vs.length) && (d.plan.roots == vs)

theorem First.projected {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {gs : Moves}
    {vs : List ℕ} (hm : Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    (d : Record) (hv : viable rs t = d.plan.lines)
    (hc : thinFirst rs gs d vs = true) : First p t rs vs := by
  obtain ⟨H,_,_,ys,hp⟩ := hm.sound
  apply First.prove hm hr hpos d hv
  simp only [thinFirst,firstCheck,Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨⟨hc.1.1.1.1,thin_sound ⟨H,_,ys,hp⟩ hr.1 hc.1.1.1.2⟩,hc.1.1.2⟩,hc.1.2⟩,hc.2⟩

end Gruppen2048.PC.ThreeFourTwoOne

#print axioms Gruppen2048.PC.Mark.Slope.projected_rule
#print axioms Gruppen2048.PC.Mark.Slope.Record.thinCount
#print axioms Gruppen2048.PC.ThreeFourTwoOne.First.projected
