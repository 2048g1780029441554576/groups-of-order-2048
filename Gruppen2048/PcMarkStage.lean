module

public import Gruppen2048.PcMarkOrbit
public import Gruppen2048.PcRoutes

/-!
# Weitergabe vollständiger Erzeugerwechsel an die nächste Stufe

Die Stufe liefert für jeden ausgewählten Code eine Gruppe mit dem
gewünschten Profil. Das Bahnzertifikat liefert die Erzeugerwechsel des
Nachfolgers und trennt ihn von normierten Codes außerhalb seiner Bahn.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

structure Marked (p : List ℕ) (rs : Code) (gs : Moves) : Prop where
  bound : Bounded rs
  sound : ∃ (H : Type) (_ : Group H), HasShape H p ∧ HasCode H rs
  full : Full rs gs

variable {p : List ℕ} {rs : Code} {gs : Moves} {b d : ℕ} {o : Orbit}
  {t : Code → ℕ → Bool} {cs : List Code}

private theorem stage_shape {G : Type} [Group G] (hstage : Stage p t cs)
    (hm : rs ∈ cs) (hc : HasCode G rs) : HasShape G p := by
  obtain ⟨H,_,hh,hq⟩ := hstage.sound _ hm
  obtain ⟨e⟩ := hq.equiv hc
  exact hh.iso e

theorem Marked.next (h : Marked p rs gs) (hstage : Stage (p ++ [1]) t cs)
    (hm : liftCode rs b ∈ cs) (hn : b ∈ normalBits rs) (ht : deltaCheck rs d = true)
    (ho : o.check rs gs b = true) :
    Marked (p ++ [1]) (liftCode rs b) (moves rs d o.autos) := by
  obtain ⟨H,_,hh,hc⟩ := h.sound
  exact ⟨liftCode_bounded h.bound b,hstage.sound _ hm,
    Orbit.full ho h.full ht h.bound hh hc hn (fun hq => stage_shape hstage hm hq)⟩

theorem Marked.apart {a : ℕ} (h : Marked p rs gs) (hstage : Stage (p ++ [1]) t cs)
    (hm : liftCode rs b ∈ cs) (hn : a ∈ normalBits rs) (ht : deltaCheck rs d = true)
    (ho : o.check rs gs b = true) (hne : o.points.all (fun s => s.tag != a) = true) :
    Apart (liftCode rs b) (liftCode rs a) := by
  intro G inst hb ha
  have hg := stage_shape hstage hm hb
  obtain ⟨H,_,hh,hc⟩ := h.sound
  obtain ⟨ys,z,hp⟩ := split_lift hb
  obtain ⟨ws,u,hq⟩ := split_lift ha
  obtain ⟨s,hs,he⟩ := (Orbit.classify ho h.full ht h.bound hh hc hg hp hn hq).1
  exact (bne_iff_ne.mp (List.all_eq_true.mp hne s hs)) he

end Gruppen2048.PC.Mark
