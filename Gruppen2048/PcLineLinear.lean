module

public import Gruppen2048.PcLinePlane
public import Gruppen2048.PcLineChange
public import Gruppen2048.PcLineUniversal

/-!
# Linearität der Maskenübergänge

Zwei verschiedene Masken und ihre Summe bilden die drei eindimensionalen
Faktoren einer Ebene. Nach einem Erzeugerwechsel sind ihre Bilder wieder
verschieden. Die Summe der beiden ersten Bilder ist der dritte Faktor.
So müssen nur die Übergänge einer Basis durch Isomorphismen belegt werden.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {H : Type} [Group H] {rs : Code} {xs ys : List H} {p : List ℕ}
  {t : Code → ℕ → Bool} {a b c d : ℕ}

theorem LineChange.add (h : LineChange rs xs ys a c) (h' : LineChange rs xs ys b d)
    (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs)
    (ha : a ∈ viable rs t) (hb : b ∈ viable rs t) (hc : c ∈ viable rs t)
    (hd : d ∈ viable rs t) (hab : a ^^^ b ∈ viable rs t) :
    c ^^^ d ∈ viable rs t ∧ LineChange rs xs ys (a ^^^ b) (c ^^^ d) := by
  have hn {u : ℕ} (hm : u ∈ viable rs t) : u ≠ 0 := by
    rintro rfl
    exact Bool.false_ne_true ((test_zero hp hh hr hpos).symm.trans (List.mem_filter.mp hm).2)
  have hne : c ≠ d := by
    rintro rfl
    have := line_change_injective hp hq hh hpos hr ha hb hc h h'
    exact hn hab (by rw [this,Nat.xor_self])
  obtain ⟨G,_,_,φ,hg,hφ,hk,hl,hl',hl''⟩ := line_plane hp hh hr ha hb hab
  obtain ⟨hcd,hs⟩ := plane_xor hq hh hpos hr hg hφ hk hc hd hne (h hl) (h' hl')
  obtain ⟨e,he,hchange,_⟩ := line_change_exists hp hq hr hab
  have hf : ∀ i ∈ [d,c,c ^^^ d], i ∈ normalBits rs ∧ t rs i = true ∧ HasLine φ rs ys i := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨(List.mem_filter.mp hd).1,(List.mem_filter.mp hd).2,h' hl'⟩
    · exact ⟨(List.mem_filter.mp hc).1,(List.mem_filter.mp hc).2,h hl⟩
    · exact ⟨(List.mem_filter.mp hcd).1,(List.mem_filter.mp hcd).2,hs⟩
  have hnodup : [d,c,c ^^^ d].Nodup := by
    rw [← pair_combos_tail]
    apply List.Nodup.tail
    apply (combos_nodup_iff _).mpr
    rw [pair_combos_tail]
    simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
      (show 0 ≠ d ∧ 0 ≠ c ∧ 0 ≠ c ^^^ d from ⟨(hn hd).symm,(hn hc).symm,(hn hcd).symm⟩)
  have hem := layer_line_exhaust hg hh hpos hφ hk hq hr hnodup hf (by rfl)
    e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2 (hchange hl'')
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hem
  refine ⟨hcd,?_⟩
  rcases hem with rfl | rfl | rfl
  · have eq := line_change_injective hp hq hh hpos hr hab hb hd hchange h'
    exfalso
    exact (hn ha (by rw [← Nat.xor_zero a,← Nat.xor_self b,← Nat.xor_assoc,eq,Nat.xor_self]))
  · have eq := line_change_injective hp hq hh hpos hr hab ha hc hchange h
    exfalso
    exact (hn hb (by rw [← Nat.zero_xor b,← Nat.xor_self a,Nat.xor_assoc,eq,Nat.xor_self]))
  · intro K _ ψ hw
    exact hchange hw

namespace Mark

abbrev LinePair := ℕ × ℕ

def pairSums : List LinePair → List LinePair
  | [] => []
  | q :: qs =>
    let ys := pairSums qs
    ys ++ q :: ys.map (fun v => (q.1 ^^^ v.1,q.2 ^^^ v.2))

theorem pairSums_sound (hp : Presents rs xs) (hq : Presents rs ys) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (qs : List LinePair)
    (hbase : ∀ q ∈ qs, LineChange rs xs ys q.1 q.2)
    (hviable : ∀ q ∈ pairSums qs, q.1 ∈ viable rs t ∧ q.2 ∈ viable rs t) :
    ∀ q ∈ pairSums qs, LineChange rs xs ys q.1 q.2 := by
  induction qs with
  | nil => intro q h; contradiction
  | cons a as ih =>
    rw [pairSums] at hviable ⊢
    rw [List.forall_mem_cons] at hbase
    have hs := ih hbase.2 (fun q h => hviable q (List.mem_append_left _ h))
    have ha := hviable a (List.mem_append_right _ List.mem_cons_self)
    intro q h
    have hqv := hviable _ h
    rcases List.mem_append.mp h with h | h
    · intro K _ φ hl; exact hs _ h hl
    rcases List.mem_cons.mp h with rfl | h
    · intro K _ φ hl; exact hbase.1 hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have hv' := hviable _ (List.mem_append_left _ hv)
    intro K _ φ hl
    exact (LineChange.add hbase.1 (hs _ hv) hp hq hh hpos hr ha.1 hv'.1 ha.2 hv'.2 hqv.1).2 hl

theorem lineAction_linear {g pre : Images} {ms : List LineMove} {qs ps : List LinePair}
    {vs : List ℕ} (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hv : viable rs t = vs)
    (hg : quickMap rs rs g pre = true)
    (hm : ms.all (LineMove.valid rs g) = true) (he : ms.map (fun m => (m.src,m.dst)) = qs)
    (hs : pairSums qs = ps) (ht : ps.all (fun q => vs.contains q.1 && vs.contains q.2) = true) :
    LineAction rs g ps := by
  subst vs
  subst ps
  obtain ⟨him,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hr.1 hg
  have hq := presents_substW hp rfl him hcov
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at ht
  have hb : ∀ q ∈ qs, LineChange rs xs (substW xs g) q.1 q.2 := by
    intro q hq G _ φ hl
    exact lineAction_of_moves hm he hr.1 q hq hl
  apply lineAction_of_universal hp
  intro q hq' G _ φ hl
  exact pairSums_sound hp hq hh hpos hr qs hb ht _ hq' hl

end Mark

end Gruppen2048.PC
