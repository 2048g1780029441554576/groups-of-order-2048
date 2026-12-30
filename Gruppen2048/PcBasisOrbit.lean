module

public import Gruppen2048.PcBasisCandidate
public import Gruppen2048.PcBasisJoin
public import Gruppen2048.PcLayerPlaneCover

/-!
# Unterscheidung der Basen der letzten Schicht

Die Masken erlauben eine direkte Zählung. Eine konkrete Präsentation für
jede Gruppe der letzten Stufe ist dafür entbehrlich.
-/

@[expose] public section

namespace Gruppen2048.PC

open Mark

variable {p : List ℕ} {k : ℕ} {t : Code → ℕ → Bool} {rs : Code} {gs : Moves}
    {as small : LineTable} {ts : List Lines} {bs ds vs : List ℕ}

theorem Mark.trapped_of_subset (ha : ∀ a ∈ as, a ∈ small)
    (ht : trapped vs small ts bs = true) : trapped vs as ts bs = true := by
  simp only [trapped,Bool.and_eq_true,List.all_eq_true] at ht ⊢
  exact ⟨ht.1,fun s hs => ⟨(ht.2 _ hs).1,fun a hm => (ht.2 s hs).2 a (ha a hm)⟩⟩

theorem Mark.Marked.basisApart (hm : Marked p rs gs) (hr : Ready p t rs)
    (hpos : 0 < p.length) (ha : LineActions rs gs as)
    (h₁ : GoodBasis k (viable rs t) bs) (h₂ : GoodBasis k (viable rs t) ds)
    (ht : trapped (viable rs t) as ts bs = true) (hn : avoids ts ds = true) :
    LabelApart p k (rs,bs) (rs,ds) := by
  intro G _ _ hg hc hd
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  obtain ⟨φ,hφ,hkφ,hb⟩ := hc.factors hp hh hpos hr hg h₁
  obtain ⟨χ,hχ,hkχ,hd'⟩ := hd.factors hp hh hpos hr hg h₂
  obtain ⟨ys,hy,he⟩ := (hg.layer_unmarked_iff hg hh hpos χ hχ hkχ φ hφ hkφ hp hr).mp
    ⟨MulEquiv.refl G⟩
  obtain ⟨s,hs,hl⟩ := ha.propagate (φ := φ) hm.bound ht (hm.full hp hy) fun a h =>
    (hb a (h₁.admissible h).1 (h₁.admissible h).2).mpr h
  have hn' := List.all_eq_true.mp hn s hs
  have hex : s.all ((combos ds).tail.contains ·) = true := by
    refine List.all_eq_true.mpr ?_
    intro b h
    obtain ⟨hv,hline⟩ := hl b h
    obtain ⟨hnb,htb⟩ := List.mem_filter.mp hv
    exact List.contains_iff_mem.mpr ((hd' b hnb htb).mp ((he b hnb htb).mpr hline))
  rw [hex] at hn'
  contradiction

theorem good_plane {vs bs : List ℕ} (hm : bs ∈ planeBases vs) : GoodBasis 2 vs bs := by
  obtain ⟨a,ha,c,hc,_,_,hac,rfl⟩ := mem_planeBases.mp hm
  refine ⟨rfl,?_⟩
  rw [pair_combos_tail]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hc,ha,hac⟩

theorem Mark.Marked.basisBlock (hm : Marked p rs gs) (hr : Ready p t rs)
    (hpos : 0 < p.length) {rows : List (List ℕ)} (hv : viable rs t = vs)
    (hw : ∀ b ∈ rows, GoodBasis 2 vs b)
    (hc : ∀ {G : Type} [Group G] {b : List ℕ}, b ∈ planeBases vs →
      HasBasis p 2 G (rs,b) → ∃ d ∈ rows, HasBasis p 2 G (rs,d))
    (hd : (labels rs rows).Pairwise (LabelApart p 2)) : BasisBlock p 2 rs rows := by
  subst vs
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  refine ⟨?_,fun b hb => (hw b hb).sound hp hh hr,?_,hd⟩
  · intro G _ _ hg hparent
    obtain ⟨bs,hb,hb'⟩ := (planeBases_cover _).candidates rfl (fun _ h => good_plane h)
      hg hpos hr hparent
    exact hc hb hb'
  · intro G K _ _ _ _ b hb hG hK h₁ h₂
    exact (hw b hb).unique hp hh hpos hr hG hK h₁ h₂

end Gruppen2048.PC
