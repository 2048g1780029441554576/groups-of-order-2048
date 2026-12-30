module

public import Gruppen2048.PcGrowPlane
public import Gruppen2048.PcMatchedJoin

/-! Die geprüften Zeilen einer Zwischenschicht können als Teilbasen in der
nächsten Stufe dienen, auch wenn am Ende nur Anzahlen bekannt sind. -/

@[expose] public section

namespace Gruppen2048.PC

variable {p : List ℕ} {rs : Code} {k : ℕ}

theorem FlagCoverAt.of_count_zero
    (h : ∃ bs, BasisBlock p k rs bs ∧ bs.length = 0) : FlagCoverAt p k rs [] := by
  obtain ⟨bs,hb,hl⟩ := h
  have he := List.length_eq_zero_iff.mp hl
  subst bs
  intro G _ _ hg hc
  exact hb.cover hg hc

theorem FlagCoverAt.afterRows {t : Code → ℕ → Bool} {j m : ℕ} {vs : List ℕ}
    {rows dst : List (List ℕ)} {codes : List Code}
    (h : FlagCoverAt p k rs rows) (hj : j < k) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hv : viable rs t = vs) (hw : LayerRows t j rs rows codes)
    (hm : vs.all (masked m) = true) (ht : MaskTargets rs vs m rows dst) :
    FlagCoverAt p k rs dst := by
  have hgood : ∀ bs ∈ rows, GoodBasis j vs bs := by
    intro bs hb
    obtain ⟨ss,_,row⟩ := hw.forward hb
    refine ⟨row.length,fun a ha => ?_⟩
    rw [← hv]
    exact List.mem_filter.mpr ⟨row.normal a ha,List.all_eq_true.mp row.grows a ha⟩
  intro G _ _ hg hc
  exact h.viaMaskTargets hpos hr hv hm hj hgood ht hg hc

end Gruppen2048.PC
