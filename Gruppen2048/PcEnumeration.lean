module

public import Gruppen2048.PcBase22Shape
public import Gruppen2048.PcReduce
public import Gruppen2048.PcTerminalFast
public import Gruppen2048.PcCard

/-!
Der vollständige Verzweigungsschritt. Die kombinatorischen Prüfungen sind
von der Auswahl der Isomorphievertreter unabhängig.
-/

@[expose] public section

namespace Gruppen2048.PC

def Exhausts (p : List ℕ) (cs : List Code) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∃ rs ∈ cs, HasCode G rs

structure Stage (p : List ℕ) (t : Code → ℕ → Bool) (cs : List Code) : Prop where
  cover : Exhausts p cs
  ready : ∀ rs ∈ cs, Ready p t rs
  sound : ∀ rs ∈ cs, ∃ (H : Type) (_ : Group H), HasShape H p ∧ HasCode H rs

theorem initialStage : Stage [2,2] grows22 base22s where
  cover := fun _ _ _ hg => base22_cover hg
  ready := by
    intro rs hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨H,_,xs,hp⟩ := base22_realizes hv
    obtain ⟨x,y,z,t,rfl⟩ := List.length_eq_four.mp hp.rels.length
    have hb := base22_bounded hv
    refine ⟨hb, ?_⟩
    intro G inst b ys u hq
    exact ⟨hp.grows22_iff (hp.base22_shape hv) (hp.base22_mem hv) hb hq,
      hp.grows22_last (hp.base22_shape hv) (hp.base22_mem hv) hb hq⟩
  sound := by
    intro rs hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨H,_,xs,hp⟩ := base22_realizes hv
    exact ⟨H,_,HasCode.base22_shape ⟨xs,hp⟩ hv,_,hp⟩

variable {p : List ℕ} {t : Code → ℕ → Bool} {cs ds : List Code}

inductive Checked (t : Code → ℕ → Bool) : List Code → List Code → Prop
  | nil : Checked t [] []
  | cons {rs : Code} {cs ds : List Code} {c : Batch} :
      c.check t rs = true → Checked t cs ds → Checked t (rs::cs) (c.output rs ++ ds)

theorem Checked.forward (h : Checked t cs ds) {rs : Code} (hr : rs ∈ cs) :
    ∃ c : Batch, c.check t rs = true ∧ ∀ ss ∈ c.output rs, ss ∈ ds := by
  induction h with
  | nil => contradiction
  | @cons rs cs ds c hc _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨c,hc,fun _ hm => List.mem_append_left _ hm⟩
    · obtain ⟨k,hk,h⟩ := ih hr
      exact ⟨k,hk,fun ss hm => List.mem_append_right _ (h ss hm)⟩

theorem Checked.backward (h : Checked t cs ds) {ss : Code} (hs : ss ∈ ds) :
    ∃ rs ∈ cs, ∃ c : Batch, c.check t rs = true ∧ ss ∈ c.output rs := by
  induction h with
  | nil => contradiction
  | @cons rs cs ds c hc _ ih =>
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨rs,List.mem_cons_self,c,hc,hs⟩
    · obtain ⟨r,hr,h⟩ := ih hs
      exact ⟨r,List.mem_cons_of_mem _ hr,h⟩

theorem Stage.next (h : Stage p t cs) (hc : Checked t cs ds) :
    Stage (p ++ [1]) growsFast ds where
  cover := by
    intro G inst fin hg
    obtain ⟨rs,hr,hp⟩ := h.cover _ hg.parent
    obtain ⟨c,hc,hs⟩ := hc.forward hr
    obtain ⟨ss,hm,hq⟩ := (h.ready _ hr).output_cover hc hg hp
    exact ⟨ss,hs ss hm,hq⟩
  ready := by
    intro ss hs
    obtain ⟨rs,hr,c,hc,hm⟩ := hc.backward hs
    obtain ⟨hb,H,_,xs,y,hp,hh,hl⟩ := (h.ready _ hr).output_sound hc hm
    refine ⟨hb, ?_⟩
    intro G inst b ys z hq
    exact ⟨hp.growsFast_iff hh hl hb hq, hp.growsFast_last hh hl hb hq⟩
  sound := by
    intro ss hs
    obtain ⟨rs,hr,c,hc,hm⟩ := hc.backward hs
    obtain ⟨_,H,_,xs,y,hp,hh,_⟩ := (h.ready _ hr).output_sound hc hm
    exact ⟨H,_,hh,_,hp⟩

theorem Stage.count_le (h : Stage p t cs) : profileCount p ≤ cs.length :=
  count_le_codes p cs h.cover

end Gruppen2048.PC
