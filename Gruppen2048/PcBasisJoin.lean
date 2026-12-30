module

public import Gruppen2048.PcHasBasis
public import Gruppen2048.PcCountLabels

/-!
# Zusammenführen von Maskenbasen verschiedener Elterngruppen

Eine Marke besteht aus einem Elterncode und einer Maskenbasis. Für jeden
Elterncode beschreibt ein Block die Kinder vollständig, realisiert und bis
auf Isomorphie eindeutig. Marken verschiedener Blöcke schließen sich aus,
weil der Quotient nach der letzten Schicht den Elterncode festlegt. Damit
zählt die Gesamtliste der Marken die Isomorphietypen genau.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Eine Marke ist ein Elterncode zusammen mit einer Maskenbasis. -/
abbrev BasisLabel := Code × List ℕ

/-- Zwei Marken schließen sich aus, wenn keine endliche Gruppe mit dem
verlängerten Profil beide trägt. -/
def LabelApart (p : List ℕ) (k : ℕ) (a b : BasisLabel) : Prop :=
  ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [k]) →
    HasBasis p k G a → HasBasis p k G b → False

/-- Die Marken eines Blocks zu einem festen Elterncode. -/
def labels (rs : Code) (rows : List (List ℕ)) : List BasisLabel := rows.map (fun b => (rs,b))

/-- Ein Block klassifiziert alle Kinder eines festen Elterncodes. -/
structure BasisBlock (p : List ℕ) (k : ℕ) (rs : Code) (rows : List (List ℕ)) : Prop where
  cover : ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [k]) →
    HasCode (G ⧸ series G p.length) rs → ∃ b ∈ rows, HasBasis p k G (rs,b)
  sound : ∀ b ∈ rows, ∃ (G : Type) (_ : Group G), HasShape G (p ++ [k]) ∧ HasBasis p k G (rs,b)
  unique : ∀ {G K : Type} [Group G] [Group K] [Finite G] [Finite K] {b : List ℕ}, b ∈ rows →
    HasShape G (p ++ [k]) → HasShape K (p ++ [k]) → HasBasis p k G (rs,b) →
    HasBasis p k K (rs,b) → Nonempty (G ≃* K)
  distinct : (labels rs rows).Pairwise (LabelApart p k)

/-- Eine Liste von Elterncodes mit je einem Block; die zweite Liste sammelt
alle Marken der Blöcke in derselben Reihenfolge. -/
inductive BasisBlocks (p : List ℕ) (k : ℕ) : List Code → List BasisLabel → Prop
  | nil : BasisBlocks p k [] []
  | cons {r rs rows cs} : BasisBlock p k r rows → BasisBlocks p k rs cs →
      BasisBlocks p k (r::rs) (labels r rows ++ cs)

/-- Die Marken eines Blocks sind genau die Paare aus Elterncode und Zeile. -/
theorem mem_labels_iff {r : Code} {rows : List (List ℕ)} {c : BasisLabel} :
    c ∈ labels r rows ↔ ∃ b ∈ rows, (r,b) = c := by
  unfold labels
  exact List.mem_map

/-- Jede Zeile eines Blocks liefert eine Marke. -/
theorem label_mem_labels {r : Code} {rows : List (List ℕ)} {b : List ℕ}
    (hb : b ∈ rows) : (r,b) ∈ labels r rows :=
  mem_labels_iff.mpr ⟨b,hb,rfl⟩

/-- Zu jeder Marke der Gesamtliste gehören ein Elterncode, dessen Block und
eine Zeile dieses Blocks. -/
theorem BasisBlocks.row_of_mem {p : List ℕ} {k : ℕ} {rs : List Code} {cs : List BasisLabel}
    (h : BasisBlocks p k rs cs) {c : BasisLabel} (hc : c ∈ cs) :
    ∃ r ∈ rs, ∃ (rows : List (List ℕ)) (b : List ℕ),
      BasisBlock p k r rows ∧ b ∈ rows ∧ c = (r,b) := by
  induction h with
  | nil => simp at hc
  | cons hb _ ih =>
    rcases List.mem_append.mp hc with hm | hm
    · obtain ⟨b,hbm,he⟩ := mem_labels_iff.mp hm
      exact ⟨_,List.mem_cons_self,_,b,hb,hbm,he.symm⟩
    · obtain ⟨r,hr,rows,b,hb',hbm,he⟩ := ih hm
      exact ⟨r,List.mem_cons_of_mem _ hr,rows,b,hb',hbm,he⟩

/-- Zu jedem Elterncode gehört ein Block, dessen sämtliche Zeilen als Marken
in der Gesamtliste vorkommen. -/
theorem BasisBlocks.block_of_mem {p : List ℕ} {k : ℕ} {rs : List Code} {cs : List BasisLabel}
    (h : BasisBlocks p k rs cs) {r : Code} (hr : r ∈ rs) :
    ∃ rows : List (List ℕ), BasisBlock p k r rows ∧ ∀ b ∈ rows, (r,b) ∈ cs := by
  induction h with
  | nil => simp at hr
  | cons hb _ ih =>
    rcases List.mem_cons.mp hr with he | hm
    · subst he
      exact ⟨_,hb,fun b hbm => List.mem_append.mpr (Or.inl (label_mem_labels hbm))⟩
    · obtain ⟨rows,hb',hrows⟩ := ih hm
      exact ⟨rows,hb',fun b hbm => List.mem_append.mpr (Or.inr (hrows b hbm))⟩

/-- Schließen sich die Elterncodes paarweise aus, so auch alle Marken: Eine
gemeinsame Gruppe zweier Blöcke hätte einen Quotienten mit beiden Codes. -/
theorem BasisBlocks.pairwise {p : List ℕ} {k : ℕ} {rs : List Code} {cs : List BasisLabel}
    (h : BasisBlocks p k rs cs) (ha : rs.Pairwise Apart) :
    cs.Pairwise (LabelApart p k) := by
  induction h with
  | nil => exact .nil
  | cons hb hs ih =>
    obtain ⟨hne,ht⟩ := List.pairwise_cons.mp ha
    refine List.pairwise_append.mpr ⟨hb.distinct,ih ht,?_⟩
    intro x hx y hy G _ _ hg hcx hcy
    obtain ⟨b,_,rfl⟩ := mem_labels_iff.mp hx
    obtain ⟨s,hsm,_,b',_,_,rfl⟩ := hs.row_of_mem hy
    exact hne s hsm (hcx.parent hg) (hcy.parent hg)

/-- Jede endliche Gruppe mit dem verlängerten Profil trägt eine Marke, denn
ihr Quotient nach der letzten Schicht realisiert einen der Elterncodes. -/
theorem BasisBlocks.cover {p : List ℕ} {k : ℕ} {rs : List Code} {cs : List BasisLabel}
    {t : Code → ℕ → Bool} (h : BasisBlocks p k rs cs) (s : Stage p t rs)
    {G : Type} [Group G] [Finite G] (hg : HasShape G (p ++ [k])) :
    ∃ c ∈ cs, HasBasis p k G c := by
  obtain ⟨r,hr,hc⟩ := s.cover _ hg.layer_parent
  obtain ⟨rows,hb,hrows⟩ := h.block_of_mem hr
  obtain ⟨b,hbm,hG⟩ := hb.cover hg hc
  exact ⟨(r,b),hrows b hbm,hG⟩

/-- Jede Marke der Gesamtliste wird durch eine Gruppe realisiert. -/
theorem BasisBlocks.sound {p : List ℕ} {k : ℕ} {rs : List Code} {cs : List BasisLabel}
    (h : BasisBlocks p k rs cs) {c : BasisLabel} (hc : c ∈ cs) :
    ∃ (G : Type) (_ : Group G), HasShape G (p ++ [k]) ∧ HasBasis p k G c := by
  obtain ⟨r,_,rows,b,hb,hbm,rfl⟩ := h.row_of_mem hc
  exact hb.sound b hbm

/-- Gruppen mit derselben Marke aus der Gesamtliste sind isomorph. -/
theorem BasisBlocks.unique {p : List ℕ} {k : ℕ} {rs : List Code} {cs : List BasisLabel}
    (h : BasisBlocks p k rs cs) {G K : Type} [Group G] [Group K] [Finite G] [Finite K]
    {c : BasisLabel} (hc : c ∈ cs) (hG : HasShape G (p ++ [k])) (hK : HasShape K (p ++ [k]))
    (h1 : HasBasis p k G c) (h2 : HasBasis p k K c) : Nonempty (G ≃* K) := by
  obtain ⟨r,_,rows,b,hb,hbm,rfl⟩ := h.row_of_mem hc
  exact hb.unique hbm hG hK h1 h2

/-- Die Gesamtliste der Marken zählt die Isomorphietypen mit dem
verlängerten Profil genau. -/
theorem BasisBlocks.count_eq {p : List ℕ} {k : ℕ} {rs : List Code} {cs : List BasisLabel}
    {t : Code → ℕ → Bool} (h : BasisBlocks p k rs cs) (s : Stage p t rs) (ha : rs.Pairwise Apart)
    (hp : ∀ x ∈ p ++ [k], 0 < x) (hs : (p ++ [k]).sum = 11) :
    profileCount (p ++ [k]) = cs.length := by
  refine count_eq_labels (p ++ [k]) cs (@HasBasis p k) hp hs ?_ ?_ ?_ ?_ ?_
  · -- Vollständigkeit über den Elternquotienten.
    intro G _ _ hg
    exact h.cover s hg
  · -- Realisierung jeder Marke.
    intro c hc
    exact h.sound hc
  · -- Invarianz unter Isomorphie.
    intro G K _ _ c hc e
    exact hc.iso e
  · -- Eindeutigkeit innerhalb einer Marke.
    intro G K _ _ _ _ c hc hG hK h1 h2
    exact h.unique hc hG hK h1 h2
  · -- Trennung verschiedener Marken.
    exact h.pairwise ha

end Gruppen2048.PC
