module

public import Gruppen2048.PcBasisJoin

/-!
# Kompositionelles Zählen von Blockmarken

`BlockSize p k rs n` besagt, dass die Elterncodes `rs` durch Blöcke mit
insgesamt `n` Marken klassifiziert sind. Die Markenliste selbst bleibt hinter
einem Existenzquantor verborgen. Teilergebnisse lassen sich daher getrennt
beweisen und anschließend zusammenfügen, sodass die Beweisterme flach bleiben
und nur noch Zahlen addiert werden müssen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Blockfolgen lassen sich aneinanderhängen; die Markenlisten werden dabei
in derselben Reihenfolge verkettet. -/
theorem BasisBlocks.append {p : List ℕ} {k : ℕ} {rs ss : List Code}
    {cs ds : List BasisLabel} (a : BasisBlocks p k rs cs) (b : BasisBlocks p k ss ds) :
    BasisBlocks p k (rs ++ ss) (cs ++ ds) := by
  induction a with
  | nil => exact b
  | cons h _ ih =>
    -- Umklammern, damit der erste Block wieder vorne steht.
    rw [List.cons_append, List.append_assoc]
    exact BasisBlocks.cons h ih

/-- Die Elterncodes `rs` besitzen Blöcke mit zusammen genau `n` Marken. -/
def BlockSize (p : List ℕ) (k : ℕ) (rs : List Code) (n : ℕ) : Prop :=
  ∃ cs : List BasisLabel, BasisBlocks p k rs cs ∧ cs.length = n

/-- Ohne Elterncodes gibt es keine Marken. -/
theorem BlockSize.nil {p : List ℕ} {k : ℕ} : BlockSize p k [] 0 :=
  ⟨[], BasisBlocks.nil, rfl⟩

/-- Ein weiterer Block erhöht die Anzahl der Marken um seine Zeilenzahl. -/
theorem BlockSize.cons {p : List ℕ} {k : ℕ} {r : Code} {rs : List Code}
    {rows : List (List ℕ)} {n : ℕ} (a : BasisBlock p k r rows) (b : BlockSize p k rs n) :
    BlockSize p k (r::rs) (rows.length + n) := by
  obtain ⟨cs,hcs,hn⟩ := b
  refine ⟨labels r rows ++ cs,BasisBlocks.cons a hcs,?_⟩
  simp only [labels, List.length_append, List.length_map, hn]

/-- Beim Verketten zweier Codelisten addieren sich die Markenzahlen. -/
theorem BlockSize.append {p : List ℕ} {k : ℕ} {rs ss : List Code} {n m : ℕ}
    (a : BlockSize p k rs n) (b : BlockSize p k ss m) :
    BlockSize p k (rs ++ ss) (n+m) := by
  obtain ⟨cs,hcs,hn⟩ := a
  obtain ⟨ds,hds,hm⟩ := b
  refine ⟨cs ++ ds,BasisBlocks.append hcs hds,?_⟩
  rw [List.length_append, hn, hm]

/-- Bilden die Elterncodes eine vollständige Stufe und schließen sie sich
paarweise aus, so ist die Markenzahl die Anzahl der Isomorphietypen mit dem
verlängerten Profil. -/
theorem BlockSize.count_eq {p : List ℕ} {k : ℕ} {rs : List Code} {n : ℕ}
    {t : Code → ℕ → Bool} (h : BlockSize p k rs n) (s : Stage p t rs)
    (ha : rs.Pairwise Apart) (hp : ∀ x ∈ p ++ [k], 0 < x) (hs : (p ++ [k]).sum = 11) :
    profileCount (p ++ [k]) = n := by
  obtain ⟨cs,hcs,hn⟩ := h
  exact (BasisBlocks.count_eq hcs s ha hp hs).trans hn

end Gruppen2048.PC
