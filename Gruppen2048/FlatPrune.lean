module

public import Gruppen2048.FlatOrbit
public import Gruppen2048.PcNoLastPlane

/-! Eine Zwischenstufe braucht nur diejenigen Codes, die überhaupt
noch eine weitere Schicht zulassen. Das Verwerfen geschieht erst
nach der Klassifikation aller Basen. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC PC.Mark

variable {p : List ℕ} {r s : Code} {t : Code → ℕ → Bool} {gs : Moves}
  {cs : List Code} {b : List ℕ} {bs : List (List ℕ)}

def Extends (p : List ℕ) (G : Type) [Group G] :=
  ∀ r, HasCode G r → BasisBlock p 1 r [] → False

theorem extends_parent {G : Type} [Group G] [Finite G] (hg : HasShape G (p ++ [1])) :
    Extends p (G ⧸ series G p.length) := by
  intro r hr he
  obtain ⟨_,h,_⟩ := he.cover hg hr
  contradiction

inductive Pick (p : List ℕ) (t : Code → ℕ → Bool) (r : Code) :
    List (List ℕ) → List Code → Prop
  | nil : Pick p t r [] []
  | keep {b : List ℕ} {s : Code} {bs : List (List ℕ)} {cs : List Code} : LayerRow t 1 r b s → Pick p t r bs cs → Pick p t r (b::bs) (s::cs)
  | drop {b : List ℕ} {s : Code} {bs : List (List ℕ)} {cs : List Code} : LayerRow t 1 r b s → BasisBlock (p ++ [1]) 1 s [] →
      Pick p t r bs cs → Pick p t r (b::bs) cs

theorem discard (hm : Marked p r gs) (hr : Ready p t r) (hp : 0 < p.length)
    (row : LayerRow t 1 r b s) (hv : viable s (growsLayer r.length 1) = []) :
    BasisBlock (p ++ [1]) 1 s [] :=
  (singleBases_cover []).empty hv (row.next_ready hm hr hp) (by simp) rfl

theorem Pick.backward (h : Pick p t r bs cs) (hs : s ∈ cs) :
    ∃ b ∈ bs, LayerRow t 1 r b s := by
  induction h with
  | nil => contradiction
  | keep row _ ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_,List.mem_cons_self,row⟩
    obtain ⟨b,hb,hr⟩ := ih hs
    exact ⟨_,List.mem_cons_of_mem _ hb,hr⟩
  | drop _ _ _ ih =>
    obtain ⟨b,hb,hr⟩ := ih hs
    exact ⟨_,List.mem_cons_of_mem _ hb,hr⟩

theorem Pick.forward (h : Pick p t r bs cs) (hb : b ∈ bs) :
    ∃ s, LayerRow t 1 r b s ∧ (s ∈ cs ∨ BasisBlock (p ++ [1]) 1 s []) := by
  induction h with
  | nil => contradiction
  | keep row _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_,row,.inl List.mem_cons_self⟩
    obtain ⟨s,hrow,hs⟩ := ih hb
    exact ⟨_,hrow,hs.imp_left (List.mem_cons_of_mem _)⟩
  | drop row he _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_,row,.inr he⟩
    exact ih hb

theorem basis_row (hm : Marked p r gs) (hr : Ready p t r) (hp : 0 < p.length)
    (row : LayerRow t 1 r b s) {G : Type} [Group G] (hc : HasCode G s) :
    HasBasis p 1 G (r,b) := by
  obtain ⟨H,_,hh,xs,hx⟩ := hm.sound
  obtain ⟨φ,hφ,hk,hl⟩ := row.factors hx hh hp hr hc
  exact ⟨H,_,hh,φ,xs,hφ,hk,hx,fun a ha =>
    (hl a (row.normal a ha) (List.all_eq_true.mp row.grows a ha)).mpr ha⟩

theorem Pick.apart (h : Pick p t r bs cs) (hm : Marked p r gs) (hr : Ready p t r)
    (hp : 0 < p.length) (hd : (labels r bs).Pairwise (LabelApart p 1)) :
    cs.Pairwise Apart := by
  induction h with
  | nil => exact .nil
  | drop _ _ _ ih => exact ih (List.pairwise_cons.mp hd).2
  | keep row rest ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hd
    refine List.pairwise_cons.mpr ⟨?_,ih h₂⟩
    intro s hs G _ hc hc'
    obtain ⟨b,hb,hrow⟩ := rest.backward hs
    obtain ⟨H,_,hh,xs,hx⟩ := hm.sound
    obtain ⟨K,_,hk,hk'⟩ := row.sound hx hh hp hr
    obtain ⟨e⟩ := hk'.equiv hc
    obtain ⟨ys,hy⟩ := hc
    have := hy.finite
    exact h₁ _ (label_mem_labels hb) (hk.iso e)
      (basis_row hm hr hp row ⟨_,hy⟩) (basis_row hm hr hp hrow hc')

structure Step (p : List ℕ) (r : Code) (cs : List Code) : Prop where
  cover : ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [1]) →
    HasCode (G ⧸ series G p.length) r → Extends (p ++ [1]) G → ∃ s ∈ cs, HasCode G s
  parent : ∀ s ∈ cs, ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [1]) →
    HasCode G s → HasCode (G ⧸ series G p.length) r
  sound : ∀ s ∈ cs, ∃ (G : Type) (_ : Group G), HasShape G (p ++ [1]) ∧ HasCode G s
  apart : cs.Pairwise Apart

theorem step (hm : Marked p r gs) (hr : Ready p t r) (hp : 0 < p.length)
    (hl : BasisBlock p 1 r bs) (h : Pick p t r bs cs) : Step p r cs := by
  obtain ⟨H,_,hh,xs,hx⟩ := hm.sound
  refine ⟨?_,?_,?_,h.apart hm hr hp hl.distinct⟩
  · intro G _ _ hg hc he
    obtain ⟨b,hb,hb'⟩ := hl.cover hg hc
    obtain ⟨s,row,hs⟩ := h.forward hb
    obtain ⟨K,_,hk,ys,hy⟩ := row.sound hx hh hp hr
    have := hy.finite
    have hm' := basis_row hm hr hp row (G := K) ⟨_,hy⟩
    obtain ⟨e⟩ := hl.unique hb hk hg hm' hb'
    have hc' := HasCode.iso ⟨_,hy⟩ e
    exact ⟨s,hs.resolve_right (he _ hc'),hc'⟩
  · intro s hs G _ _ hg hc
    obtain ⟨b,_,hrow⟩ := h.backward hs
    exact (basis_row hm hr hp hrow hc).parent hg
  · intro s hs
    obtain ⟨b,_,hrow⟩ := h.backward hs
    exact hrow.sound hx hh hp hr

theorem barren (hr : Ready p t r) (hp : 0 < p.length) (hv : viable r t = []) :
    Step p r [] := by
  have h := (singleBases_cover []).empty hv hr hp rfl
  refine ⟨?_,by simp,by simp,.nil⟩
  intro G _ _ hg hc _
  obtain ⟨_,hm,_⟩ := h.cover hg hc
  contradiction

end Gruppen2048.Flat
