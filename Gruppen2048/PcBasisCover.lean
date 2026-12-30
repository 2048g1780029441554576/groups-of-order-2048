module

public import Gruppen2048.PcLayerStage

/-!
# Abdeckung durch zulässige Maskenbasen

Eine Auswahlliste darf für denselben Unterraum mehrere Basen enthalten.
Entscheidend ist, dass jeder zulässige Raum eine der angegebenen Basen enthält.
-/

@[expose] public section

namespace Gruppen2048.PC

def BasisCover (k : ℕ) (vs : List ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ b : Fin k → ℕ, 0 ∉ maskLines b → (∀ a ∈ maskLines b, a ∈ vs) →
    ∃ ys ∈ rows, ∀ y ∈ ys, y ∈ maskLines b

variable {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {k : ℕ}
    {vs : List ℕ} {rows : List (List ℕ)} {cs : List Code}

theorem BasisCover.cover (h : BasisCover k vs rows) (hv : viable rs t = vs)
    (hw : LayerRows t k rs rows cs) {G : Type} [Group G] [Finite G]
    (hg : HasShape G (p ++ [k])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hc : HasCode (G ⧸ series G p.length) rs) :
    ∃ ss ∈ cs, HasCode G ss := by
  obtain ⟨xs,hp⟩ := hc
  let φ := QuotientGroup.mk' (series G p.length)
  have hk : Nat.card φ.ker = 2^k := by
    rw [show φ.ker = series G p.length from QuotientGroup.ker_mk' _]
    exact hg.last_layer.1
  obtain ⟨d,hn,_,K,_,_,ψ,e,_,hd⟩ := hg.realized_masks hg.layer_parent φ
    (QuotientGroup.mk'_surjective _) hk hp hr
  have ht := List.all_eq_true.mp ((hd.shape_iff hp hg.layer_parent hr).mp (hg.iso e))
  have hz : 0 ∉ maskLines d := fun h => Bool.false_ne_true
    ((test_zero hp hg.layer_parent hr hpos).symm.trans (ht 0 h))
  subst vs
  obtain ⟨bs,hm,hs⟩ := h d hz fun x hx =>
    List.mem_filter.mpr ⟨(hd.line hp hr.1 hn hx).1,ht x hx⟩
  obtain ⟨s,hmem,hrw⟩ := hw.forward hm
  exact ⟨s,hmem,(hrw.cover hp hg.layer_parent hpos hr hd hn hs).iso e.symm⟩

theorem Stage.by_bases (s : Stage p t [rs]) (hpos : 0 < p.length)
    (hv : viable rs t = vs) (h : BasisCover k vs rows) (hw : LayerRows t k rs rows cs) :
    Stage (p ++ [k]) (growsLayer p.sum k) cs where
  cover := by
    intro G _ _ hg
    obtain ⟨r,hr,hc⟩ := s.cover _ hg.layer_parent
    obtain rfl := List.mem_singleton.mp hr
    exact h.cover hv hw hg hpos (s.ready _ List.mem_cons_self) hc
  sound := by
    intro ss hs
    obtain ⟨bs,_,row⟩ := hw.backward hs
    obtain ⟨H,_,hh,xs,hp⟩ := s.sound _ List.mem_cons_self
    exact row.sound hp hh hpos (s.ready _ List.mem_cons_self)
  ready := by
    intro ss hs
    obtain ⟨bs,_,row⟩ := hw.backward hs
    obtain ⟨H,_,hh,xs,hp⟩ := s.sound _ List.mem_cons_self
    obtain ⟨G,_,hg,ys,hq⟩ := row.sound hp hh hpos (s.ready _ List.mem_cons_self)
    have hlen : rs.length = p.sum := by
      have he := hh 0
      rw [series_zero, Subgroup.card_top, hp.card, List.drop_zero] at he
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) he
    rw [← hlen]
    exact layer_ready hp hh hq hg row.bound row.size row.proj

end Gruppen2048.PC
