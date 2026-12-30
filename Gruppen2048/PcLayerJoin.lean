module

public import Gruppen2048.PcLayerFactors
public import Gruppen2048.PcRoutes
public import Mathlib.Data.List.Forall2

/-!
# Zusammenführen der Kinder verschiedener Elterngruppen

Innerhalb eines Blocks ist die Verschiedenheit der Kinder schon bewiesen.
Ein gemeinsamer Vertreter zweier verschiedener Blöcke würde nach
Quotientieren durch das letzte Reihenglied beide Elterncodes realisieren.
-/

@[expose] public section

namespace Gruppen2048.PC

def LayerBlock (p : List ℕ) (k : ℕ) (r : Code) (cs : List Code) : Prop :=
  cs.Pairwise (DistinctAt (p ++ [k])) ∧
    ∀ ss ∈ cs, ∀ {G : Type} [Group G] [Finite G],
      HasShape G (p ++ [k]) → HasCode G ss → HasCode (G ⧸ series G p.length) r

theorem layer_join {p : List ℕ} {k : ℕ} {rs : List Code} {css : List (List Code)}
    (h : List.Forall₂ (LayerBlock p k) rs css) (ha : rs.Pairwise Apart) :
    css.flatten.Pairwise (DistinctAt (p ++ [k])) := by
  induction h with
  | nil => exact .nil
  | cons hb hs ih =>
    obtain ⟨hne,ht⟩ := List.pairwise_cons.mp ha
    rw [List.flatten_cons,List.pairwise_append]
    refine ⟨hb.1,ih ht,?_⟩
    intro x hx y hy G _ _ hg hcx hcy
    obtain ⟨ys,hys,hm⟩ := List.mem_flatten.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hys
    have hj' := hj.trans_eq hs.length_eq.symm
    exact hne _ (List.getElem_mem hj') (hb.2 x hx hg hcx) ((hs.get hj' hj).2 y hm hg hcy)

variable {p : List ℕ} {k : ℕ} {rs : Code} {cs : List Code} {t : Code → ℕ → Bool}
  {rows : List (List ℕ)}

theorem LayerRows.of_forall₂ (h : List.Forall₂ (LayerRow t k rs) rows cs) :
    LayerRows t k rs rows cs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-- Die Projektion einer geprüften Zeile identifiziert die Elterngruppe
mit dem Quotienten nach der letzten Schicht. -/
theorem layerBlock_of_rows (hs : ∃ (H : Type) (_ : Group H), HasShape H p ∧ HasCode H rs)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hrows : LayerRows t k rs rows cs)
    (hd : cs.Pairwise (DistinctAt (p ++ [k]))) : LayerBlock p k rs cs := by
  obtain ⟨H,_,hh,xs,hp⟩ := hs
  refine ⟨hd,?_⟩
  intro ss hm G _ _ hg hc
  obtain ⟨_,_,hrow⟩ := hrows.backward hm
  obtain ⟨φ,hφ,hk,_⟩ := hrow.factors hp hh hpos hr hc
  obtain ⟨e⟩ := hg.layer_parent_equiv hh φ hφ hk
  exact HasCode.iso ⟨xs,hp⟩ e.symm

theorem layerBlock_of_forall₂ (hs : ∃ (H : Type) (_ : Group H), HasShape H p ∧ HasCode H rs)
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (hrows : List.Forall₂ (LayerRow t k rs) rows cs)
    (hd : cs.Pairwise (DistinctAt (p ++ [k]))) : LayerBlock p k rs cs :=
  layerBlock_of_rows hs hpos hr (LayerRows.of_forall₂ hrows) hd

end Gruppen2048.PC
