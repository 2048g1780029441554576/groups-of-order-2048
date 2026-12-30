module

public import Gruppen2048.PcGraphTail
public import Gruppen2048.PcFrameMove

/-!
# Züge auf Graphen

Eine Substitution der Erzeuger wirkt auf den Masken der Faktoren durch eine
lineare Abbildung `U` von `Vec 8`. Überführt `U` den Graphen zum Parameter `x`
in den Graphen zum Parameter `T x`, so erhält die Abbildung `T` der Parameter
die beschriebene Gruppe. Die Relation `Lift` hält einen einzelnen solchen Zug
fest, die Eigenschaft `KeepsGraph` nur noch seine Wirkung auf Gruppen mit
vorgegebener Maskenbasis. Letztere ist unter Verkettung abgeschlossen.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-- Die Substitution `g` wirkt auf den Graphen durch die Abbildung `T` der
Parameter. Dabei beschreibt `U` die Wirkung auf den Masken und `B` den
zugehörigen Wechsel der Koordinaten auf dem Graphen. Die homogenisierende
Koordinate bleibt fest. -/
def Lift (rs : Code) (bs g : List ℕ) (T : Vec 16 →ₗ[F] Vec 16) : Prop :=
  (∀ x, T x 15 = x 15) ∧
    ∃ (U : Vec 8 →ₗ[F] Vec 8) (B : Vec 5 →ₗ[F] Vec 5),
      Step rs bs g U ∧ Function.Surjective B ∧
        ∀ x v, U (evalG x v) = evalG (T x) (B v)

/-- Die Abbildung `T` der Parameter erhält die durch Graphen beschriebenen
Gruppen. -/
def KeepsGraph (p : List ℕ) (rs : Code) (bs : List ℕ)
    (T : Vec 16 →ₗ[F] Vec 16) : Prop :=
  ∀ {G : Type} [Group G] {q r : Param}, r.val = T q.val →
    HasBasis p 5 G (rs,rowBits bs q.val) → HasBasis p 5 G (rs,rowBits bs r.val)

variable {rs : Code} {p bs g : List ℕ} {T : Vec 16 →ₗ[F] Vec 16}

/-- Ein Zug erhält Präsentationen von `rs`. -/
theorem Lift.presents (hs : Lift rs bs g T) {H : Type} [Group H] {xs : List H}
    (hp : Presents rs xs) : Presents rs (Mark.substW xs g) := by
  obtain ⟨_,U,B,hstep,_,_⟩ := hs
  exact (hstep.2 hp).1

/-- Ein Zug überführt die Faktoren zu den Masken eines Graphen in die
Faktoren zu den Masken des Bildgraphen. -/
theorem Lift.lines (hs : Lift rs bs g T) (hl : bs.length = 8)
    {G H : Type} [Group G] [Group H] {φ : G →* H} {xs : List H} {q r : Param}
    (hp : Presents rs xs) (he : r.val = T q.val)
    (h : ∀ a ∈ (combos (rowBits bs q.val)).tail, HasLine φ rs xs a) :
    ∀ a ∈ (combos (rowBits bs r.val)).tail, HasLine φ rs (Mark.substW xs g) a := by
  intro a ha
  obtain ⟨_,U,B,hstep,hB,hU⟩ := hs
  obtain ⟨w,hw,ew⟩ := (row_mem hl r.val a).mp ha
  -- Der Koordinatenvektor des Bildgraphen hat ein Urbild unter `B`.
  obtain ⟨v,ev⟩ := hB w
  have hv : v ≠ 0 := by
    intro hz
    apply hw
    rw [← ev, hz, map_zero]
  -- Die Maske zum Urbild gehört zum alten Graphen.
  have hline : HasLine φ rs xs (encode bs (evalG q.val v)) :=
    h _ ((row_mem hl q.val _).mpr ⟨v,hv,rfl⟩)
  have himg : U (evalG q.val v) = evalG r.val w := by
    rw [hU, ev, ← he]
  have hch : LineChange rs xs (Mark.substW xs g)
      (encode bs (evalG q.val v)) (encode bs (U (evalG q.val v))) :=
    (hstep.2 hp).2 (evalG q.val v)
  have hr : HasLine φ rs (Mark.substW xs g)
      (encode bs (U (evalG q.val v))) := hch hline
  rw [himg, ew] at hr
  exact hr

/-- Jeder Zug erhält die durch Graphen beschriebenen Gruppen. -/
theorem Lift.keeps (hs : Lift rs bs g T) (hl : bs.length = 8) :
    KeepsGraph p rs bs T := by
  intro G _ q r he hb
  obtain ⟨H,hH,hshape,φ,xs,hsurj,hker,hp,hlines⟩ := hb
  have hp' : Presents rs xs := hp
  have hlines' : ∀ a ∈ (combos (rowBits bs q.val)).tail,
      HasLine φ rs xs a := hlines
  have hn : ∀ a ∈ (combos (rowBits bs r.val)).tail,
      HasLine φ rs (Mark.substW xs g) a := hs.lines hl hp' he hlines'
  have hq : Presents rs (Mark.substW xs g) := hs.presents hp'
  exact ⟨H,hH,hshape,φ,Mark.substW xs g,hsurj,hker,hq,hn⟩

/-- Die identische Abbildung erhält jede beschriebene Gruppe. -/
theorem KeepsGraph.id (p : List ℕ) (rs : Code) (bs : List ℕ) :
    KeepsGraph p rs bs LinearMap.id := by
  intro G _ q r he hb
  have e : r = q := Subtype.ext (he.trans rfl)
  rw [e]
  exact hb

/-- Die Eigenschaft ist unter Verkettung abgeschlossen: erst `V`, danach `U`.
Damit der Zwischenwert wieder ein Parameter ist, muss `V` die homogenisierende
Koordinate erhalten. -/
theorem KeepsGraph.comp {U V : Vec 16 →ₗ[F] Vec 16}
    (hu : KeepsGraph p rs bs U) (hv : KeepsGraph p rs bs V)
    (hV : ∀ x, V x 15 = x 15) : KeepsGraph p rs bs (U.comp V) := by
  intro G _ q r he hb
  have hq : q.val 15 ≠ 0 := q.property
  have h20 : V q.val 15 ≠ 0 := fun h => hq ((hV q.val).symm.trans h)
  -- Der Zwischenparameter ist das Bild von `q` unter `V`.
  obtain ⟨m,em⟩ : ∃ m : Param, m.val = V q.val := ⟨⟨V q.val,h20⟩,rfl⟩
  have hm : HasBasis p 5 G (rs,rowBits bs m.val) := hv em hb
  have er : r.val = U m.val := by
    rw [em]
    exact he
  exact hu er hm

end Gruppen2048.PC.Graph
