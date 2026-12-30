module

public import Gruppen2048.PcFlagLink

/-! Transport aller Geraden einer Schicht durch eine einzige Substitution. -/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

variable {rs : Code} {vs ps qs : List ℕ} {g pre : Images}

theorem Shift.ident (hs : ps ⊆ vs) (hn : ps.Nodup) :
    Shift rs vs ps (Mark.ident rs.length) ps := by
  refine ⟨?_,hn,rfl,?_⟩
  · intro H _ xs hp
    rwa [substW_ident hp.rels]
  intro q hq
  refine ⟨hs hq,q,hq,hs hq,?_⟩
  intro G H _ _ φ xs hl
  have he : substW xs (Mark.ident rs.length) = xs := by
    obtain ⟨A,_,_,ψ,ys,_,_,hp,hm,_⟩ := hl
    have hy : rs.length = ys.length := by simpa using hp.rels.length.symm
    have hx : rs.length = xs.length := by rw [hy, ← hm, List.length_map]
    rw [substW, Mark.ident, List.map_map]
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, hx]
    intro i h₁ h₂
    rw [List.getElem_map, List.getElem_range, Function.comp_apply, word_single xs i h₂]
  rw [he]
  exact hl

def shiftCheck (rs : Code) (vs ps : List ℕ) (g pre : Images) (qs : List ℕ)
    (ms : List LineMove) : Bool :=
  quickMap rs rs g pre && decide qs.Nodup && (qs.length == ps.length) &&
    qs.all fun q => vs.contains q && ms.any fun m =>
      m.dst == q && ps.contains m.src && vs.contains m.src && m.valid rs g

theorem shift_of_check {ms : List LineMove} (hb : Bounded rs)
    (hc : shiftCheck rs vs ps g pre qs ms = true) : Shift rs vs ps g qs := by
  simp only [shiftCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨hg,hn⟩,hl⟩,ht⟩ := hc
  refine ⟨preserves_of_quick hb hg,hn,hl,?_⟩
  intro q hq
  obtain ⟨hv,m,_,⟨⟨rfl,hm⟩,hu⟩,hw⟩ := ht q hq
  refine ⟨hv,m.src,hm,hu,?_⟩
  intro G H _ _ φ xs hp
  exact LineMove.apply hw hb hp

end Gruppen2048.PC.Mark.Flag
