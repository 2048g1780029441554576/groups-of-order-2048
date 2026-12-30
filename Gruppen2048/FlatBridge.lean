module

public import Gruppen2048.FlatPrune
public import Gruppen2048.FlatStage

/-! Die gefilterte Stufe genügt für alle nachfolgenden Schichten.
Die Eigenschaft des Quadrats wird längs des Quotienten transportiert. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC

variable {p : List ℕ} {d e h : ℕ} {rs ss : List Code} {t : Code → ℕ → Bool}

inductive Steps (p : List ℕ) : List Code → List Code → Prop
  | nil : Steps p [] []
  | cons {r : Code} {rs cs ss : List Code} : Step p r cs → Steps p rs ss →
      Steps p (r::rs) (cs ++ ss)

theorem Steps.cover (h : Steps p rs ss) {G : Type} [Group G] [Finite G]
    (hg : HasShape G (p ++ [1])) (he : Extends (p ++ [1]) G)
    (hc : ∃ r ∈ rs, HasCode (G ⧸ series G p.length) r) :
    ∃ s ∈ ss, HasCode G s := by
  induction h with
  | nil => exact hc.elim fun _ h => (List.not_mem_nil h.1).elim
  | cons h _ ih =>
    obtain ⟨r,hr,hc⟩ := hc
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨s,hs,hc'⟩ := h.cover hg hc he
      exact ⟨_,List.mem_append_left _ hs,hc'⟩
    · obtain ⟨s,hs,hc'⟩ := ih ⟨_,hr,hc⟩
      exact ⟨_,List.mem_append_right _ hs,hc'⟩

theorem Steps.parent (h : Steps p rs ss) {G : Type} [Group G] [Finite G]
    (hg : HasShape G (p ++ [1])) {s : Code} (hs : s ∈ ss) (hc : HasCode G s) :
    ∃ r ∈ rs, HasCode (G ⧸ series G p.length) r := by
  induction h with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨_,List.mem_cons_self,h.parent _ hs hg hc⟩
    obtain ⟨r,hr,hc'⟩ := ih hs
    exact ⟨_,List.mem_cons_of_mem _ hr,hc'⟩

theorem Steps.apart (h : Steps p rs ss) (ha : rs.Pairwise Apart) : ss.Pairwise Apart := by
  induction h with
  | nil => exact .nil
  | cons h rest ih =>
    obtain ⟨hne,ht⟩ := List.pairwise_cons.mp ha
    refine List.pairwise_append.mpr ⟨h.apart,ih ht,?_⟩
    intro x hx y hy G _ hc hc'
    obtain ⟨K,_,hk,hk'⟩ := h.sound x hx
    obtain ⟨f⟩ := hk'.equiv hc
    obtain ⟨xs,hxs⟩ := hc
    have := hxs.finite
    obtain ⟨r,hr,hr'⟩ := rest.parent (hk.iso f) hy hc'
    exact hne _ hr (h.parent _ hx (hk.iso f) ⟨_,hxs⟩) hr'

structure Pool (d e h : ℕ) (rs : List Code) : Prop where
  cover : ∀ {G : Type} [Group G] [Finite G], Shape G d e h →
    Extends (layers d e h) G → ∃ r ∈ rs, HasCode G r
  skip : ∀ {G : Type} [Group G] [Finite G], HasShape G (layers d e h) →
    ∀ r ∈ rs, HasCode G r → Skip G 2
  apart : rs.Pairwise Apart

theorem pool (hs : Stage (layers d e h) t rs) (ha : rs.Pairwise Apart)
    (hh : h ≤ 1) (hc : rs.all checked = true) :
    Pool d e h (rs.filter fun r => !long r) := by
  refine ⟨?_,?_,ha.filter _⟩
  · intro G _ _ hg _
    obtain ⟨r,hr,xs,hx⟩ := hs.cover _ hg.size
    have he := check_iff hg.size hh hx (hs.ready _ hr).1 (List.all_eq_true.mp hc _ hr)
    exact ⟨_,List.mem_filter.mpr ⟨hr,by cases hl : long r <;> first | rfl | exact (he.mp hl hg.skip).elim⟩,xs,hx⟩
  · rintro G _ _ hg r hr ⟨xs,hx⟩
    obtain ⟨hr,hl⟩ := List.mem_filter.mp hr
    have he := check_iff hg hh hx (hs.ready _ hr).1 (List.all_eq_true.mp hc _ hr)
    by_contra hn
    simp [he.mpr hn] at hl

theorem skip_up {G : Type} [Group G]
    (hs : Skip (G ⧸ series G (layers d e h).length) 2) : Skip G 2 := by
  apply hs.pull (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  rw [QuotientGroup.ker_mk',layers_length]
  exact series_antitone (by omega)

theorem Pool.next (a : Pool d e h rs) (b : Steps (layers d e h) rs ss) :
    Pool d e (h+1) ss := by
  refine ⟨?_,?_,b.apart a.apart⟩
  · intro G _ _ hg he
    have hs := hg.size
    rw [layers_step] at hs he
    exact b.cover hs he (a.cover hg.parent (extends_parent hs))
  · intro G _ _ hg s hs hc
    rw [layers_step] at hg
    obtain ⟨r,hr,hr'⟩ := b.parent hg hs hc
    exact skip_up (d := d) (e := e) (h := h) (a.skip hg.layer_parent _ hr hr')

theorem Pool.count (a : Pool d e h rs) {cs : List BasisLabel}
    (b : BasisBlocks (layers d e h) 1 rs cs) :
    Nat.card (Labels d e (h+1)) = cs.length := by
  let c := catalog d e (h+1)
  have size (i : c.I) : HasShape (c.entry i).H (layers d e h ++ [1]) := by
    rw [← layers_step]
    exact (c.entry i).shape.size
  have hex (i : c.I) : ∃ n : Fin cs.length, HasBasis (layers d e h) 1 (c.entry i).H (cs.get n) := by
    obtain ⟨r,hr,hc⟩ := a.cover (c.entry i).shape.parent (extends_parent (size i))
    obtain ⟨rows,hb,hrows⟩ := b.block_of_mem hr
    obtain ⟨v,hv,hv'⟩ := hb.cover (size i) hc
    obtain ⟨n,hn⟩ := List.mem_iff_get.mp (hrows v hv)
    exact ⟨n,hn.symm ▸ hv'⟩
  choose f hf using hex
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      have hi := hf i
      rw [he] at hi
      exact c.apart i j (b.unique (List.get_mem _ _) (size i) (size j) hi (hf j))
    · intro n
      obtain ⟨r,hr,rows,v,hb,hv,hn⟩ := b.row_of_mem (List.get_mem cs n)
      obtain ⟨G,_,hs,hc⟩ := hb.sound v hv
      have : Finite G := Nat.finite_of_card_ne_zero (by rw [shape_card hs]; positivity)
      have hr' := a.skip hs.layer_parent _ hr (hc.parent hs)
      have hg : Shape G d e (h+1) :=
        ⟨by rw [layers_step]; exact hs,skip_up (d := d) (e := e) (h := h) hr'⟩
      obtain ⟨i,⟨j⟩⟩ := c.complete G hg
      have hi : HasBasis (layers d e h) 1 (c.entry i).H (cs.get n) := by
        rw [hn]
        exact hc.iso j.symm
      have hd := List.pairwise_iff_getElem.mp (b.pairwise a.apart)
      refine ⟨i,Fin.ext ?_⟩
      rcases lt_trichotomy (f i).val n.val with he|he|he
      · exact (hd _ _ _ _ he (size i) (hf i) hi).elim
      · exact he
      · exact (hd _ _ _ _ he (size i) hi (hf i)).elim
  exact (Nat.card_congr (Equiv.ofBijective f hb)).trans (Nat.card_fin _)

end Gruppen2048.Flat
