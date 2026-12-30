module

public import Gruppen2048.PcLayerSquares

/-!
# Anzahl der verschiedenen Quadrate

Aus einer Liste q berechneter Wortnummern der Quadrate wird die Anzahl der
verschiedenen Quadrate der Gruppe abgelesen. Wegen der Eindeutigkeit der
Normalwörter entsprechen verschiedene Nummern verschiedenen Elementen, daher
genügt es, die Wiederholungen aus q zu streichen.
-/

@[expose] public section

namespace Gruppen2048.PC

section Listen

variable {α : Type*} [BEq α] [LawfulBEq α]

/-- Gemeinsame Induktion über eine Längenschranke: `eraseDups` liefert eine
Liste ohne Wiederholungen mit denselben Einträgen. -/
theorem eraseDups_spec_of_length_le (n : ℕ) (l : List α) (h : l.length ≤ n) :
    l.eraseDups.Nodup ∧ ∀ b, b ∈ l.eraseDups ↔ b ∈ l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [List.eraseDups_nil]
    | cons a l => simp at h
  | succ n ih =>
    cases l with
    | nil => simp [List.eraseDups_nil]
    | cons a l =>
      have hl : (l.filter fun b => !b == a).length ≤ l.length :=
        List.length_filter_le _ _
      rw [List.length_cons] at h
      obtain ⟨hn, hm⟩ := ih (l.filter fun b => !b == a) (by omega)
      rw [List.eraseDups_cons]
      constructor
      · refine List.nodup_cons.mpr ⟨fun ha => ?_, hn⟩
        have ha' := (hm a).mp ha
        simp at ha'
      · intro b
        rw [List.mem_cons, List.mem_cons, hm b, List.mem_filter]
        by_cases hba : b = a
        · simp [hba]
        · simp [hba]

/-- Nach dem Streichen der Wiederholungen sind alle Einträge verschieden. -/
theorem eraseDups_list_nodup (l : List α) : l.eraseDups.Nodup :=
  (eraseDups_spec_of_length_le l.length l le_rfl).1

/-- Das Streichen der Wiederholungen ändert die Menge der Einträge nicht. -/
theorem mem_eraseDups_list_iff {l : List α} {b : α} : b ∈ l.eraseDups ↔ b ∈ l :=
  (eraseDups_spec_of_length_le l.length l le_rfl).2 b

end Listen

section Allgemein

variable {G : Type} [Group G] {rs : Code} {xs : List G} {n k : ℕ}

/-- Wird eine Teilmenge der Gruppe genau von den Wortnummern aus q getroffen,
so ist ihre Mächtigkeit die Anzahl der verschiedenen Einträge von q. -/
theorem Presents.card_eq_eraseDups_length (hp : Presents rs xs) {S : Set G}
    {q : List ℕ} (hS : ∀ y, y ∈ S ↔ ∃ i ∈ q, word xs i = y)
    (hq' : ∀ i ∈ q, i < 2 ^ rs.length) :
    Nat.card S = q.eraseDups.length := by
  have hmem (i : Fin q.eraseDups.length) : q.eraseDups.get i ∈ q :=
    mem_eraseDups_list_iff.mp (List.mem_iff_get.mpr ⟨i, rfl⟩)
  -- Die Positionen der bereinigten Liste zählen die Menge S ab.
  let f : Fin q.eraseDups.length → S := fun i =>
    ⟨word xs (q.eraseDups.get i), (hS _).mpr ⟨_, hmem i, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · -- Injektivität: Eindeutigkeit der Normalwörter und keine Wiederholungen.
      intro i j hij
      have he : word xs (q.eraseDups.get i) = word xs (q.eraseDups.get j) :=
        congrArg Subtype.val hij
      have hget : q.eraseDups.get i = q.eraseDups.get j :=
        hp.unique (hq' _ (hmem i)) (hq' _ (hmem j)) he
      exact List.nodup_iff_injective_get.mp (eraseDups_list_nodup q) hget
    · -- Surjektivität: Jedes Element von S besitzt eine Nummer in q.
      rintro ⟨y, hy⟩
      obtain ⟨a, ha, hay⟩ := (hS y).mp hy
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_eraseDups_list_iff.mpr ha)
      exact ⟨i, Subtype.ext ((congrArg (word xs) hi).trans hay)⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Allgemeine Fassung: Bei k zentralen Endbits vom Exponenten zwei genügt
eine Liste der Quadrate der ersten m Wörter, sofern m mindestens 2 ^ n ist. -/
theorem Presents.distinct_squares_general (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = n + k) (hterm : (List.range' n k).all (terminal rs) = true)
    {m : ℕ} (hm : 2 ^ n ≤ m) {q : List ℕ}
    (hq : q.map (word xs) = (List.range m).map (fun i => (word xs i) ^ 2))
    (hq' : ∀ i ∈ q, i < 2 ^ rs.length) :
    Nat.card (Set.range (fun x : G => x ^ 2)) = q.eraseDups.length := by
  refine hp.card_eq_eraseDups_length (fun y => ⟨?_, ?_⟩) hq'
  · -- Jedes Quadrat stimmt mit dem Quadrat eines der ersten Wörter überein.
    rintro ⟨x, hxy⟩
    obtain ⟨j, hj, hx⟩ := hp.squares_cover_general (n := n) (k := k) hb hlen hterm x
    have h : word xs j ^ 2 ∈ (List.range m).map (fun i => (word xs i) ^ 2) :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (lt_of_lt_of_le hj hm), rfl⟩
    rw [← hq] at h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    exact ⟨i, hi, (he.trans hx.symm).trans hxy⟩
  · -- Jede Nummer aus q gehört zu einem Quadrat.
    rintro ⟨i, hi, hiy⟩
    have h : word xs i ∈ q.map (word xs) := List.mem_map.mpr ⟨i, hi, rfl⟩
    rw [hq] at h
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h
    exact ⟨word xs j, hj.trans hiy⟩

end Allgemein

/-- Bei elf Erzeugern mit drei zentralen Endbits vom Exponenten zwei ist die
Anzahl der verschiedenen Quadrate die Anzahl der verschiedenen Einträge in
der Liste der 256 berechneten Wortnummern. -/
theorem Presents.distinct_squares {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) (hb : Bounded rs) (hlen : rs.length = 8+3)
    (hterm : (List.range' 8 3).all (terminal rs) = true) {q : List ℕ}
    (hq : q.map (word xs) = (List.range 256).map (fun i => (word xs i)^2))
    (hq' : ∀ i ∈ q, i < 2 ^ rs.length) :
    Nat.card (Set.range (fun x : G => x^2)) = q.eraseDups.length := by
  have hm : 2 ^ 8 ≤ 256 := by norm_num
  exact hp.distinct_squares_general (n := 8) (k := 3) (m := 256) hb hlen hterm hm hq hq'

end Gruppen2048.PC
