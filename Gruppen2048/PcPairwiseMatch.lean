module

public import Gruppen2048.PcLabelMatches
public import Mathlib.Data.Fintype.EquivFin

/-! Paarweise Verschiedenheit überträgt sich entlang einer Zuordnung
zwischen zwei gleich langen Listen.

Jedem Index der ersten Liste wird ein Index der zweiten Liste zugeordnet.
Diese Abbildung ist injektiv, wegen der gleichen Längen also auch surjektiv.
Somit stammt jedes Paar der zweiten Liste von einem Paar der ersten. -/

@[expose] public section

namespace Gruppen2048.PC

/-- Auswahl eines passenden Index in `ys` zu jedem Index in `xs`. -/
private theorem exists_matching_index {α β : Type} {xs : List α} {ys : List β}
    {M : α → β → Prop}
    (ht : ∀ a ∈ xs, ∃ b ∈ ys, M a b) :
    ∃ f : Fin xs.length → Fin ys.length,
      ∀ i : Fin xs.length, M (xs[i.val]'i.isLt) (ys[(f i).val]'(f i).isLt) := by
  have h : ∀ i : Fin xs.length, ∃ j : Fin ys.length,
      M (xs[i.val]'i.isLt) (ys[j.val]'j.isLt) := by
    intro i
    obtain ⟨b, hb, hM⟩ := ht (xs[i.val]'i.isLt) (List.getElem_mem i.isLt)
    obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hb
    refine ⟨⟨j, hj⟩, ?_⟩
    subst hjb
    exact hM
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

/-- Ein getroffener Eintrag steht nicht in Relation `S` zu sich selbst,
auch wenn er über zwei gleiche Indizes angesprochen wird. -/
private theorem index_ne_of_rel {α β : Type} {ys : List β}
    {S : β → β → Prop} {M : α → β → Prop}
    (hn : ∀ a b, M a b → ¬ S b b)
    {a : α} {j j' : Fin ys.length}
    (hM : M a (ys[j.val]'j.isLt))
    (hS : S (ys[j.val]'j.isLt) (ys[j'.val]'j'.isLt)) :
    j ≠ j' := by
  intro h
  subst h
  exact hn _ _ hM hS

/-- Die Indexabbildung einer Zuordnung ist injektiv. -/
private theorem matching_index_injective {α β : Type} {xs : List α} {ys : List β}
    {R : α → α → Prop} {S : β → β → Prop} {M : α → β → Prop}
    (hx : xs.Pairwise R)
    (hn : ∀ a b, M a b → ¬ S b b)
    (hm : ∀ a a' b b', R a a' → M a b → M a' b' → S b b' ∧ S b' b)
    (f : Fin xs.length → Fin ys.length)
    (hf : ∀ i : Fin xs.length,
      M (xs[i.val]'i.isLt) (ys[(f i).val]'(f i).isLt)) :
    Function.Injective f := by
  -- Verschiedene, geordnete Indizes haben verschiedene Bilder.
  have key : ∀ i i' : Fin xs.length, i.val < i'.val → f i ≠ f i' := by
    intro i i' hlt
    have hR := List.pairwise_iff_getElem.mp hx i.val i'.val i.isLt i'.isLt hlt
    exact index_ne_of_rel hn (hf i) (hm _ _ _ _ hR (hf i) (hf i')).1
  intro i i' h
  rcases Nat.lt_trichotomy i.val i'.val with hlt | heq | hgt
  · exact absurd h (key i i' hlt)
  · exact Fin.ext heq
  · exact absurd h.symm (key i' i hgt)

/-- Sind zwei Listen gleich lang, ist die erste paarweise `R`-verschieden und
hat jeder ihrer Einträge einen Partner in der zweiten, so ist auch die zweite
paarweise `S`-verschieden, sofern `M` die Relation `R` in `S` überführt. -/
theorem pairwise_of_matching {α β : Type} {xs : List α} {ys : List β}
    {R : α → α → Prop} {S : β → β → Prop} {M : α → β → Prop}
    (hl : xs.length = ys.length) (hx : xs.Pairwise R)
    (ht : ∀ a ∈ xs, ∃ b ∈ ys, M a b)
    (hn : ∀ a b, M a b → ¬ S b b)
    (hm : ∀ a a' b b', R a a' → M a b → M a' b' → S b b' ∧ S b' b) :
    ys.Pairwise S := by
  obtain ⟨f, hf⟩ := exists_matching_index ht
  have hinj : Function.Injective f := matching_index_injective hx hn hm f hf
  have hcard : Fintype.card (Fin xs.length) = Fintype.card (Fin ys.length) := by
    simpa only [Fintype.card_fin] using hl
  -- Injektiv zwischen gleich großen endlichen Mengen heißt surjektiv.
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
  -- Übertragung auf Paare von Indizes der zweiten Liste.
  have main : ∀ k k' : Fin ys.length, k.val < k'.val →
      S (ys[k.val]'k.isLt) (ys[k'.val]'k'.isLt) := by
    intro k k' hk
    obtain ⟨i, rfl⟩ := hsurj k
    obtain ⟨i', rfl⟩ := hsurj k'
    rcases Nat.lt_trichotomy i.val i'.val with hlt | heq | hgt
    · have hR := List.pairwise_iff_getElem.mp hx i.val i'.val i.isLt i'.isLt hlt
      exact (hm _ _ _ _ hR (hf i) (hf i')).1
    · have hii : i = i' := Fin.ext heq
      subst hii
      exact absurd hk (Nat.lt_irrefl _)
    · have hR := List.pairwise_iff_getElem.mp hx i'.val i.val i'.isLt i.isLt hgt
      exact (hm _ _ _ _ hR (hf i') (hf i)).2
  refine List.pairwise_iff_getElem.mpr ?_
  intro j j' hj hj' hlt
  exact main ⟨j, hj⟩ ⟨j', hj'⟩ hlt

end Gruppen2048.PC
