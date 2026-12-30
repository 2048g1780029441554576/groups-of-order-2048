module

public import Gruppen2048.PcLineMove
public import Mathlib.Data.List.Forall2

/-! Eine Zeile der Tabelle beschreibt die Wirkung eines Erzeugerwechsels
auf beliebig viele eindimensionale Faktoren gleichzeitig. -/

@[expose] public section

namespace Gruppen2048.PC.Mark

def LineAction (rs : Code) (g : Images) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ {G H : Type} [Group G] [Group H] {φ : G →* H} {xs : List H},
    Bounded rs → ∀ p ∈ ps, HasLine φ rs xs p.1 → HasLine φ rs (substW xs g) p.2

def LineActions (rs : Code) := List.Forall₂ (LineAction rs)

theorem lineAction_of_moves {rs : Code} {g : Images} {ms : List LineMove} {ps : List (ℕ × ℕ)}
    (hm : ms.all (LineMove.valid rs g) = true) (he : ms.map (fun m => (m.src,m.dst)) = ps) :
    LineAction rs g ps := by
  subst ps
  intro G H _ _ φ xs hb p h
  obtain ⟨m,hm',rfl⟩ := List.mem_map.mp h
  exact LineMove.apply (List.all_eq_true.mp hm _ hm') hb

theorem LineActions.find {rs : Code} {gs : Moves} {rows : List (List (ℕ × ℕ))}
    (h : LineActions rs gs rows) {g : Images} (hg : g ∈ gs) :
    ∃ ps ∈ rows, LineAction rs g ps := by
  unfold LineActions at h
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
  have hj' := hj.trans_eq h.length_eq
  exact ⟨_,List.getElem_mem hj',h.get hj hj'⟩

end Gruppen2048.PC.Mark
