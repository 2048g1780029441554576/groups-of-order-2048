module

public import Gruppen2048.PcMarkWords

/-!
# Vollständigkeit des Relationstests und Basiswechsel beim Profil [3,2]

Im Ziel einer Substitution sind alle Werte der numerischen Produkte und
Auswertungen Normalwörter. Daher liefert die Eindeutigkeit der Wörter auch
die Rückrichtung des Relationstests. Für [3,2] laufen die Basiswechsel über
eine geordnete Basis im dreidimensionalen Quotienten und eine geordnete
Basis der zweidimensionalen Schicht.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem Presents.isMap_of_relations {G : Type} [Group G] {rs ss : Code}
    {xs : List G} {a : List ℕ} (hp : Presents rs xs) (hb : Bounded rs)
    (ha : ∀ i ∈ a, i < 2 ^ rs.length) (hq : Relations ss (Mark.substW xs a)) :
    isMap ss rs a = true :=
  hp.rels.to_checks hp.unique hb ha hq

/-- Alle 168 · 6 Basiswechsel, in lexikographischer Reihenfolge. -/
def bases32 : List Mark.Images :=
  ((List.range 8).filter (fun i => i != 0)).flatMap fun i =>
    ((List.range 8).filter (fun j => j != 0 && i != j)).flatMap fun j =>
      ((List.range 8).filter (fun k => k != 0 && i != k && j != k && (i ^^^ j) != k)).flatMap
        fun k => [8,16,24].flatMap fun m =>
          ([8,16,24].filter (fun n => m != n)).map fun n => [i,j,k,m,n]

theorem mem_bases32 {i j k m n : ℕ} (hi : i < 8) (hj : j < 8) (hk : k < 8)
    (hm : m ∈ [8,16,24]) (hn : n ∈ [8,16,24]) (hmn : m ≠ n)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hk0 : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : i ^^^ j ≠ k) :
    [i,j,k,m,n] ∈ bases32 := by
  refine List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩, ?_⟩
  · simp [hi0]
  refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩, ?_⟩
  · simp [hj0, hij]
  refine List.mem_flatMap.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, ?_⟩
  · simp [hk0, hik, hjk, hx]
  exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr
    ⟨n, List.mem_filter.mpr ⟨hn, by simp [hmn]⟩, rfl⟩⟩

theorem bases32_spec {a : Mark.Images} (ha : a ∈ bases32) :
    ∃ i < 8, ∃ j < 8, ∃ k < 8, ∃ m ∈ [8,16,24], ∃ n ∈ [8,16,24],
      m ≠ n ∧ i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ^^^ j ≠ k ∧
      a = [i,j,k,m,n] := by
  unfold bases32 at ha
  obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨k,hk,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨m,hm,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨n,hn,he⟩ := List.mem_map.mp ha
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hi hj hk hn
  exact ⟨i, hi.1, j, hj.1, k, hk.1, m, hm, n, hn.1, hn.2, hi.2, hj.2.1, hk.2.1.1.1,
    hj.2.2, hk.2.1.1.2, hk.2.1.2, hk.2.2, he.symm⟩

theorem bases32_bound {a : Mark.Images} (ha : a ∈ bases32) : ∀ i ∈ a, i < 32 := by
  obtain ⟨i,hi,j,hj,k,hk,m,hm,n,hn,_,_,_,_,_,_,_,_,rfl⟩ := bases32_spec ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hn
  intro x hx
  simp at hx
  omega

theorem bases32_length : bases32.length = 1008 := by decide +kernel

end Gruppen2048.PC
