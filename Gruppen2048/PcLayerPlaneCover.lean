module

public import Gruppen2048.PcBasisCover

/-!
# Abdeckung aller Ebenen durch sortierte Basen

Ein zweidimensionaler Unterraum besitzt genau drei nichtleere Masken.
Sie haben die Form a, c und a xor c. Sortiert man sie der Größe nach,
so gilt a < c < a xor c. Es genügt daher, alle Paare a, c zulässiger
Masken aufzulisten, die diese Ungleichungen erfüllen und deren Summe
ebenfalls zulässig ist. Jede Ebene wird so durch eine Basis erfasst.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Alle Paare a < c < a xor c, deren drei Masken in der Liste liegen. -/
def planeBases (vs : List ℕ) : List (List ℕ) :=
  vs.flatMap fun a =>
    (vs.filter fun b =>
      decide (a < b) && decide (b < (a ^^^ b)) && vs.contains (a ^^^ b)).map
        (fun b => [a,b])

/-- Beschreibung der Einträge von `planeBases`. -/
theorem mem_planeBases {vs ys : List ℕ} :
    ys ∈ planeBases vs ↔
      ∃ a ∈ vs, ∃ c ∈ vs, a < c ∧ c < (a ^^^ c) ∧ (a ^^^ c) ∈ vs ∧ ys = [a,c] := by
  rw [planeBases, List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨c,hc,he⟩ := List.mem_map.mp h
    obtain ⟨hcv,ht⟩ := List.mem_filter.mp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ht
    exact ⟨a,ha,c,hcv,ht.1.1,ht.1.2,ht.2,he.symm⟩
  · rintro ⟨a,ha,c,hc,hac,hcs,hs,he⟩
    refine ⟨a,ha,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,?_⟩,he.symm⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    exact ⟨⟨hac,hcs⟩,hs⟩

/-- Eine wiederholungsfreie Liste mit mindestens zwei Einträgen
enthält zwei verschiedene Elemente. -/
theorem exists_two_of_nodup {l : List ℕ} (hl : 2 ≤ l.length) (hn : l.Nodup) :
    ∃ x ∈ l, ∃ y ∈ l, x ≠ y := by
  rcases l with _ | ⟨x,_ | ⟨y,l⟩⟩
  · simp at hl
  · simp at hl
  · refine ⟨x,List.mem_cons.mpr (Or.inl rfl),y,
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),?_⟩
    intro h
    exact (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl h))

/-- Sortierte Basis zu zwei bereits geordneten Masken. Die Summe kann
oberhalb, zwischen oder unterhalb der beiden Masken liegen. -/
theorem exists_sorted_basis_of_lt {l : List ℕ} (h0 : 0 ∉ l)
    (hc : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → (x ^^^ y) ∈ l)
    {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (hlt : x < y) :
    ∃ a ∈ l, ∃ c ∈ l, a < c ∧ c < (a ^^^ c) := by
  have hs : (x ^^^ y) ∈ l := hc x hx y hy (Nat.ne_of_lt hlt)
  have h1 : x ^^^ (x ^^^ y) = y := kernel_xor_cancel x y
  have h2 : y ^^^ (x ^^^ y) = x := by
    rw [Nat.xor_comm x y]
    exact kernel_xor_cancel y x
  -- Die Summe ist von beiden Summanden verschieden, da keiner Null ist.
  have hsx : (x ^^^ y) ≠ x := by
    intro h
    rw [h, Nat.xor_self] at h1
    apply h0
    rw [h1]
    exact hy
  have hsy : (x ^^^ y) ≠ y := by
    intro h
    rw [h, Nat.xor_self] at h2
    apply h0
    rw [h2]
    exact hx
  rcases Nat.lt_or_gt_of_ne hsy with h | h
  · rcases Nat.lt_or_gt_of_ne hsx with h' | h'
    · -- Reihenfolge: Summe, x, y
      refine ⟨x ^^^ y,hs,x,hx,h',?_⟩
      rw [Nat.xor_comm (x ^^^ y) x, h1]
      exact hlt
    · -- Reihenfolge: x, Summe, y
      refine ⟨x,hx,x ^^^ y,hs,h',?_⟩
      rw [h1]
      exact h
  · -- Reihenfolge: x, y, Summe
    exact ⟨x,hx,y,hy,hlt,h⟩

/-- Jede unter Summen verschiedener Elemente abgeschlossene Liste ohne
Null, die zwei verschiedene Elemente hat, enthält eine sortierte Basis. -/
theorem exists_sorted_basis {l : List ℕ} (h0 : 0 ∉ l)
    (hc : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → (x ^^^ y) ∈ l)
    {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    ∃ a ∈ l, ∃ c ∈ l, a < c ∧ c < (a ^^^ c) := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact exists_sorted_basis_of_lt h0 hc hx hy h
  · exact exists_sorted_basis_of_lt h0 hc hy hx h

/-- Ein Unterraum der Dimension zwei hat eine sortierte Basis. -/
theorem maskLines_exists_sorted_basis {b : Fin 2 → ℕ} (hz : 0 ∉ maskLines b) :
    ∃ a ∈ maskLines b, ∃ c ∈ maskLines b, a < c ∧ c < (a ^^^ c) := by
  have hl : (maskLines b).length + 1 = 4 :=
    maskLines_length b
  obtain ⟨x,hx,y,hy,hne⟩ :=
    exists_two_of_nodup (l := maskLines b) (by omega) (maskLines_nodup hz)
  exact exists_sorted_basis hz (fun _ hu _ hv huv => maskLines_xor hu hv huv) hx hy hne

/-- Die sortierten Paare decken alle Ebenen mit zulässigen Masken ab. -/
theorem planeBases_cover (vs : List ℕ) : BasisCover 2 vs (planeBases vs) := by
  intro b hz hs
  obtain ⟨a,ha,c,hc,hac,hcs⟩ := maskLines_exists_sorted_basis hz
  have hsum : (a ^^^ c) ∈ maskLines b := maskLines_xor ha hc (Nat.ne_of_lt hac)
  refine ⟨[a,c],mem_planeBases.mpr
    ⟨a,hs a ha,c,hs c hc,hac,hcs,hs _ hsum,rfl⟩,?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · rw [h]
    exact ha
  · rw [List.mem_singleton.mp h]
    exact hc

end Gruppen2048.PC
