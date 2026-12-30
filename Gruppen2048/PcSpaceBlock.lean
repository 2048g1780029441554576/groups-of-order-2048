module

public import Gruppen2048.PcBasisJoin
public import Gruppen2048.PcBasisFactors

/-!
# Blöcke aus endlichen Klassensystemen

Ein endlicher Indextyp `I` mit je einer guten Basis pro Index liefert einen
Block zu einem festen Elterncode, sobald jede Gruppe eine der Basen trägt und
verschiedene Indizes sich ausschließen. Die Länge des Blocks ist die
Mächtigkeit von `I`. Vier solche Blöcke zu paarweise verschiedenen
Elterncodes ergeben zusammen die Anzahl der Isomorphietypen.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

/-- Ein vollständiges und getrenntes endliches System guter Basen bildet einen
Block, dessen Länge die Anzahl der Klassen ist. -/
theorem block_of_classes {I : Type} [Finite I] {k : ℕ} {p : List ℕ} {rs : Code}
    {t : Code → ℕ → Bool}
    (hpos : 0 < p.length) (hr : Ready p t rs)
    {H : Type} [Group H] {xs : List H} (hh : HasShape H p) (hp : Presents rs xs)
    (ys : I → List ℕ) (hg : ∀ i, GoodBasis k (viable rs t) (ys i))
    (hcov : ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [k]) →
      HasCode (G ⧸ series G p.length) rs → ∃ i, HasBasis p k G (rs,ys i))
    (hsep : ∀ {G : Type} [Group G] [Finite G] {i j : I}, HasShape G (p ++ [k]) →
      HasBasis p k G (rs,ys i) → HasBasis p k G (rs,ys j) → i = j) :
    ∃ rows, BasisBlock p k rs rows ∧ rows.length = Nat.card I := by
  letI : Fintype I := Fintype.ofFinite I
  refine ⟨(Finset.univ : Finset I).toList.map ys, ⟨?_,?_,?_,?_⟩, ?_⟩
  · -- Vollständigkeit: Jede Gruppe trägt die Basis eines Index.
    intro G _ _ hG hc
    obtain ⟨i,hi⟩ := hcov hG hc
    exact ⟨ys i,
      List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ i),rfl⟩,hi⟩
  · -- Realisierung: Jede gute Basis gehört zu einer Gruppe.
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact (hg i).sound hp hh hr
  · -- Eindeutigkeit: Eine gute Basis beschreibt genau einen Isomorphietyp.
    intro G K _ _ _ _ b hb hG hK h1 h2
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact (hg i).unique hp hh hpos hr hG hK h1 h2
  · -- Trennung: Verschiedene Indizes haben keine gemeinsame Gruppe.
    unfold labels
    rw [List.pairwise_map, List.pairwise_map]
    refine List.Pairwise.imp ?_ (Finset.nodup_toList (Finset.univ : Finset I))
    intro i j hij G _ _ hG h1 h2
    exact hij (hsep (i := i) (j := j) hG h1 h2)
  · -- Die Länge der Liste ist die Mächtigkeit des Indextyps.
    rw [List.length_map, Finset.length_toList, Finset.card_univ,
      Nat.card_eq_fintype_card]

/-- Vier Blöcke zu den vier paarweise getrennten Elterncodes einer Stufe
bestimmen die Anzahl der Isomorphietypen als Summe ihrer Längen. -/
theorem blocks_four {k n₁ n₂ n₃ n₄ : ℕ} {p : List ℕ} {r₁ r₂ r₃ r₄ : Code}
    {t : Code → ℕ → Bool}
    (s : Stage p t [r₁,r₂,r₃,r₄]) (ha : [r₁,r₂,r₃,r₄].Pairwise Apart)
    (hp : ∀ x ∈ p ++ [k], 0 < x) (hs : (p ++ [k]).sum = 11)
    (h₁ : ∃ rows, BasisBlock p k r₁ rows ∧ rows.length = n₁)
    (h₂ : ∃ rows, BasisBlock p k r₂ rows ∧ rows.length = n₂)
    (h₃ : ∃ rows, BasisBlock p k r₃ rows ∧ rows.length = n₃)
    (h₄ : ∃ rows, BasisBlock p k r₄ rows ∧ rows.length = n₄) :
    profileCount (p ++ [k]) = n₁ + n₂ + n₃ + n₄ := by
  obtain ⟨b₁,hb₁,hn₁⟩ := h₁
  obtain ⟨b₂,hb₂,hn₂⟩ := h₂
  obtain ⟨b₃,hb₃,hn₃⟩ := h₃
  obtain ⟨b₄,hb₄,hn₄⟩ := h₄
  -- Die vier Blöcke werden in der Reihenfolge der Elterncodes verkettet.
  have hb : BasisBlocks p k [r₁,r₂,r₃,r₄]
      (labels r₁ b₁ ++ (labels r₂ b₂ ++ (labels r₃ b₃ ++ (labels r₄ b₄ ++ [])))) :=
    BasisBlocks.cons hb₁ (BasisBlocks.cons hb₂
      (BasisBlocks.cons hb₃ (BasisBlocks.cons hb₄ BasisBlocks.nil)))
  rw [hb.count_eq s ha hp hs]
  -- Die Länge der Gesamtliste ist die Summe der vier Blocklängen.
  simp only [labels, List.length_append, List.length_map, List.length_nil]
  omega

end Gruppen2048.PC.Plane
