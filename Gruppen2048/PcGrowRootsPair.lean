module

public import Gruppen2048.PcGrowStep

/-!
# Von den Linien zu den Ebenen bei beliebigem Endrang

Eine Fahnenüberdeckung durch einzelne Linien wird um eine zweite Maske
ergänzt. Die allgemeine Ergänzung liefert Paare `[x,r]` mit der neuen Maske
vorn. Die Fahnenlisten `flagRows vs r` enthalten dagegen Paare `[r,x]`.
Beide Paare spannen denselben Raum auf, daher genügt es, die Zielzeilen
für die Fahnenlisten nachzuweisen. Der Rang der letzten Schicht darf dabei
jede Zahl größer als eins sein.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die einzige nichtleere Teilsumme einer einelementigen Liste. -/
theorem tail_combos_root_eq (v : ℕ) : (combos [v]).tail = [v] := by
  simp [combos]

/-- Die nichtleeren Teilsummen eines Paares in der Reihenfolge der Aufzählung. -/
theorem tail_combos_rootPair_eq (v b : ℕ) :
    (combos [v,b]).tail = [b, v, v ^^^ b] := by
  simp [combos]

/-- Eine Linie aus dem Maskenraum ist eine zulässige Teilbasis der Länge eins. -/
theorem goodBasis_root {vs : List ℕ} {r : ℕ} (hr : r ∈ vs) :
    GoodBasis 1 vs [r] := by
  refine ⟨rfl, ?_⟩
  intro a ha
  rw [tail_combos_root_eq] at ha
  rw [List.mem_singleton.mp ha]
  exact hr

/-- Die beiden Einträge einer zweielementigen Teilbasis dürfen vertauscht werden. -/
theorem HasBasis.swapRootPair {p : List ℕ} {k : ℕ} {G : Type} [Group G]
    {rs : Code} {v b : ℕ} (h : HasBasis p k G (rs,[v,b])) :
    HasBasis p k G (rs,[b,v]) := by
  refine HasBasis.mono h ?_
  intro a ha
  rw [tail_combos_rootPair_eq]
  rcases mem_tail_combos_pair ha with e | e | e
  · rw [e]
    simp
  · rw [e]
    simp
  · -- Die Summe hängt nicht von der Reihenfolge ab.
    rw [e, Nat.xor_comm b v]
    simp

/-- Jede Ergänzung einer Teilbasis entsteht durch eine neue Maske, die in ihrer
Nebenklasse minimal ist und deren Nebenklasse ganz im Maskenraum liegt. -/
theorem exists_of_mem_growFlag {vs bs cs : List ℕ} (h : cs ∈ growFlag vs bs) :
    ∃ x, x ∈ vs ∧
      (∀ a ∈ (combos bs).tail, x < (x ^^^ a) ∧ (x ^^^ a) ∈ vs) ∧
      x :: bs = cs := by
  obtain ⟨x,hx,he⟩ := List.mem_map.mp h
  obtain ⟨hm,hall⟩ := List.mem_filter.mp hx
  refine ⟨x, hm, ?_, he⟩
  intro a ha
  have hq := List.all_eq_true.mp hall a ha
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hq
  exact ⟨of_decide_eq_true h1, by simpa using h2⟩

/-- Jede Ergänzung einer einzelnen Linie gehört nach dem Vertauschen der beiden
Einträge zur Fahnenliste dieser Linie. -/
theorem exists_flagRow_of_mem_growFlag {vs cs : List ℕ} {r : ℕ}
    (h : cs ∈ growFlag vs [r]) :
    ∃ x, [r,x] ∈ flagRows vs r ∧ [x,r] = cs := by
  obtain ⟨x,hx,hall,he⟩ := exists_of_mem_growFlag h
  have hr : r ∈ (combos [r]).tail := by
    rw [tail_combos_root_eq]
    exact List.mem_singleton.mpr rfl
  have hlt : x < (r ^^^ x) := by
    rw [Nat.xor_comm r x]
    exact (hall r hr).1
  exact ⟨x, mem_flagRows.mpr ⟨x,hx,hlt,rfl⟩, he⟩

/-- Zielzeilen für die Fahnenliste einer Linie sind auch Zielzeilen für alle
Ergänzungen dieser Linie. -/
theorem FlagTargets.growRoot {rs : Code} {vs : List ℕ} {r : ℕ}
    {dst : List (List ℕ)} (h : FlagTargets rs (flagRows vs r) dst) :
    FlagTargets rs (growFlag vs [r]) dst := by
  intro p k G _ cs hm hb
  obtain ⟨x,hx,he⟩ := exists_flagRow_of_mem_growFlag hm
  subst he
  exact h hx (HasBasis.swapRootPair hb)

/-- Der Schritt von den Linien zu den Ebenen für beliebigen Rang `k > 1` der
letzten Schicht. Es genügt, die Fahnenliste jeder Vertreterlinie auf die
Zielzeilen zu bringen. -/
theorem FlagCoverAt.fromRoots {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    {k : ℕ} {roots vs : List ℕ} {dst : List (List ℕ)}
    (h : FlagCoverAt p k rs (roots.map (fun v => [v]))) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hv : viable rs t = vs) (hk : 1 < k)
    (hall : ∀ r ∈ roots, r ∈ vs)
    (hw : ∀ r ∈ roots, FlagTargets rs (flagRows vs r) dst) :
    FlagCoverAt p k rs dst := by
  -- Alle Ausgangszeilen sind zulässige Teilbasen der Länge eins.
  have hgood : ∀ bs ∈ roots.map (fun v => [v]), GoodBasis 1 vs bs := by
    intro bs hm
    obtain ⟨r,hrr,he⟩ := List.mem_map.mp hm
    have he' : [r] = bs := he
    rw [← he']
    exact goodBasis_root (hall r hrr)
  -- Die Ergänzungen jeder Ausgangszeile erreichen die Zielzeilen.
  have hstep : ∀ bs ∈ roots.map (fun v => [v]),
      FlagTargets rs (growFlag vs bs) dst := by
    intro bs hm
    obtain ⟨r,hrr,he⟩ := List.mem_map.mp hm
    have he' : [r] = bs := he
    rw [← he']
    intro p₁ k₁ G _ cs hcs hc
    exact FlagTargets.growRoot (hw r hrr) hcs hc
  intro G _ _ hg hq
  exact FlagCoverAt.next (j := 1) h hpos hr hv hk hgood hstep hg hq

end Gruppen2048.PC
