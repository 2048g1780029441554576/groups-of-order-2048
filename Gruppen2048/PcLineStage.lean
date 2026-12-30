module

public import Gruppen2048.PcLineTransfer
public import Gruppen2048.PcLineForest
public import Gruppen2048.PcLayerSingle

/-!
# Reduktion der Nachfolger mit eindimensionaler letzter Schicht

Die Tabellen von Erzeugerwechseln liefern auch die zur Reduktion benötigten
Isomorphismen. Jede zusätzliche Maske wird aus einer bereits erreichten
Maske gewonnen. Für diesen Schritt genügt eine Teilliste der Wechsel.
-/

@[expose] public section

namespace Gruppen2048.PC

open Mark

variable {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {vs reps rest : List ℕ}
    {gs : Moves} {as : LineTable}

theorem Stage.all_single (s : Stage p t [rs]) (hv : viable rs t = vs) :
    Stage (p ++ [1]) growsFast (vs.map (liftCode rs)) := by
  let c : Batch := ⟨vs,[]⟩
  have hc : c.check t rs = true := by
    change (vs.all ((viable rs t).contains ·) && true &&
      (viable rs t).all fun b => vs.contains b || false) = true
    rw [hv]
    simp [List.all_eq_true]
  have h := s.next (.cons hc .nil)
  simpa only [List.append_nil, Batch.output, c] using h

theorem Stage.spanned (s : Stage p t [rs]) (hpos : 0 < p.length)
    (hv : viable rs t = vs) (ha : LineActions rs gs as)
    (hg : ∀ g ∈ gs, ∃ pre, quickMap rs rs g pre = true)
    (hc : spans vs as reps rest = true) :
    Stage (p ++ [1]) growsFast (reps.map (liftCode rs)) := by
  have h := s.all_single hv
  have inc : ∀ r ∈ reps.map (liftCode rs), r ∈ vs.map (liftCode rs) :=
    fun r hr => by
      obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hr
      exact List.mem_map.mpr ⟨v,spans_subset hc v hv',rfl⟩
  refine ⟨?_,fun r hr => h.ready r (inc r hr),fun r hr => h.sound r (inc r hr)⟩
  intro G _ _ hG
  obtain ⟨r,hr,hcr⟩ := h.cover G hG
  obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hr
  obtain ⟨H,_,hh,xs,hp⟩ := s.sound _ List.mem_cons_self
  have hr := s.ready _ List.mem_cons_self
  have he : ∀ a ∈ as, ∀ q ∈ a, q.1 ∈ vs → q.2 ∈ vs →
      (HasCode G (liftCode rs q.1) ↔ HasCode G (liftCode rs q.2)) := by
    intro a ha' q hq h₁ h₂
    obtain ⟨g,hg',hga⟩ := ha.getAction ha'
    obtain ⟨pre,hpre⟩ := hg g hg'
    obtain ⟨hi,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hr.1 hpre
    have hu := presents_substW hp rfl hi hcov
    exact hga.equiv hq hp hu hh hpos hr (hv.symm ▸ h₁) (hv.symm ▸ h₂)
  obtain ⟨w,hw,hcw⟩ := spans_sound hc (fun b => HasCode G (liftCode rs b)) he v hm hcr
  exact ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,hcw⟩

end Gruppen2048.PC
