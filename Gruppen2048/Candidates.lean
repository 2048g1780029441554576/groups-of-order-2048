module

public import Gruppen2048.Tables

/-!
Die offenen Fälle sind endlich indiziert. Die Kandidatenliste enthält alle
positiven geordneten Zerlegungen von 11 mit erstem Teil mindestens 2 und
der geforderten Länge. Eine solche Zerlegung muss nicht realisierbar sein.
-/

@[expose] public section

namespace Gruppen2048

def bump : Shape → Shape
  | [] => []
  | a :: l => (a + 1) :: l

/-- Alle positiven geordneten Zerlegungen von n+1. -/
def parts : ℕ → List Shape
  | 0 => [[1]]
  | n + 1 => (parts n).map (1 :: ·) ++ (parts n).map bump

private theorem bump_inj : Function.Injective bump := by
  intro l r
  cases l <;> cases r <;> simp [bump]

theorem parts_sound {n : ℕ} {p : Shape} (h : p ∈ parts n) :
    p.sum = n + 1 ∧ ∀ x ∈ p, 0 < x := by
  induction n generalizing p with
  | zero =>
    simp only [parts, List.mem_singleton] at h
    subst p
    simp
  | succ n ih =>
    rw [parts, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨hs, hp⟩ := ih hq
      simp [hs, Nat.add_comm]
      exact hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨hs, hp⟩ := ih hq
      cases q with
      | nil => simp at hs
      | cons a l =>
        simp only [bump, List.sum_cons, List.forall_mem_cons] at hs hp ⊢
        exact ⟨by omega, Nat.succ_pos _, hp.2⟩

theorem parts_complete {n : ℕ} {p : Shape} (hs : p.sum = n + 1) (hp : ∀ x ∈ p, 0 < x) :
    p ∈ parts n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp at hs
    | cons a l =>
      simp only [List.sum_cons, List.forall_mem_cons] at hs hp
      cases l with
      | nil =>
        simp only [List.sum_nil] at hs
        have : a = 1 := by omega
        simp [parts, this]
      | cons b r =>
        simp only [List.sum_cons, List.forall_mem_cons] at hs hp
        omega
  | succ n ih =>
    cases p with
    | nil => simp at hs
    | cons a l =>
      simp only [List.sum_cons, List.forall_mem_cons] at hs hp
      rw [parts, List.mem_append]
      by_cases ha : a = 1
      · subst a
        exact Or.inl (List.mem_map_of_mem (ih (p := l) (by omega) hp.2))
      · right
        have h : (a-1) :: l ∈ parts n := by
          apply ih
          · rw [List.sum_cons]; omega
          · rw [List.forall_mem_cons]; exact ⟨by omega, hp.2⟩
        exact List.mem_map.mpr ⟨_, h, by simp only [bump, Nat.sub_add_cancel hp.1]⟩

theorem parts_nodup (n : ℕ) : (parts n).Nodup := by
  induction n with
  | zero => simp [parts]
  | succ n ih =>
    rw [parts, List.nodup_append]
    refine ⟨ih.map (by intro a b; simp), ih.map bump_inj, ?_⟩
    intro x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    cases q with
    | nil => simp [bump]
    | cons a l =>
      have ha := (parts_sound hq).2 a List.mem_cons_self
      simp [bump, Nat.ne_of_gt ha]

def candidates (c : ℕ) : List Shape :=
  ((parts 9).map bump).filter (fun p => p.length == c)

theorem candidates_nodup (c : ℕ) : (candidates c).Nodup :=
  ((parts_nodup 9).map bump_inj).filter _

theorem candidate_iff (p : Shape) (c : ℕ) : p ∈ candidates c ↔ Admissible c p := by
  rw [candidates, List.mem_filter, beq_iff_eq, List.mem_map]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h⟩
    obtain ⟨hs, hp⟩ := parts_sound hq
    cases q with
    | nil => simp at hs
    | cons a l =>
      refine ⟨h, ?_⟩
      simp only [bump, List.sum_cons, List.headD_cons, List.forall_mem_cons] at hs hp ⊢
      exact ⟨by omega, by omega, Nat.succ_pos _, hp.2⟩
  · rintro ⟨hl, hs, hd, hp⟩
    refine ⟨?_, hl⟩
    cases p with
    | nil => simp at hs
    | cons a l =>
      simp only [List.sum_cons, List.headD_cons, List.forall_mem_cons] at hs hd hp
      refine ⟨(a-1) :: l, parts_complete ?_ ?_, ?_⟩
      · rw [List.sum_cons]; omega
      · rw [List.forall_mem_cons]; exact ⟨by omega, hp.2⟩
      · simp only [bump, Nat.sub_add_cancel hp.1]

/-- Vollständige Summenformel, auch für Profile mit keinem einzigen Vertreter. -/
theorem sum_over_candidates (c : ℕ) (hc : c < 11) :
    classCount c = ((candidates c).map profileCount).sum := by
  apply count_fibers profile _ (candidates_nodup c) (fun t => height t = c)
  intro t
  rw [candidate_iff]
  exact ⟨fun h => (profile_length t).symm.trans h.1,
    fun h => h ▸ admissible_profile t (h.trans_lt hc)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem candidate_counts :
    ([2,3,4,5,6,7,8,9,10].map (fun c => (candidates c).length)) =
      [9,36,84,126,126,84,36,9,1] := by decide +kernel

theorem table_lengths :
    ([rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,rows10].map List.length) =
      [7,18,25,25,16,9,4,2,1] := by decide

/-- Der Wert der externen Rechnung. Fehlende Einträge stehen für Null. -/
def predicted (p : Shape) : Table → ℕ
  | [] => 0
  | r :: rs => if p = r.1 then r.2 else predicted p rs

theorem predicted_present {rs : Table} (hn : (rs.map Prod.fst).Nodup)
    {r : Shape × ℕ} (hr : r ∈ rs) : predicted r.1 rs = r.2 := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [predicted]
    · have hne : r.1 ≠ a.1 := by
        intro he
        exact hn.1 (List.mem_map.mpr ⟨r, hr, he⟩)
      rw [predicted, ite_eq_right hne]
      exact ih hn.2 hr

theorem predicted_absent {rs : Table} {p : Shape} (h : p ∉ rs.map Prod.fst) :
    predicted p rs = 0 := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [predicted, ite_eq_right h.1]
    exact ih h.2

/-- Pro Kandidat ist genau eine Kardinalitätsaussage zu prüfen. -/
theorem matches_iff_candidates {rs : Table} {c n : ℕ} (hv : Valid c rs n) :
    Matches c rs ↔ ∀ p ∈ candidates c, profileCount p = predicted p rs := by
  constructor
  · intro hm p hp
    by_cases h : p ∈ rs.map Prod.fst
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      rw [predicted_present hv.1 hr, hm.entries r hr]
    · rw [predicted_absent h, hm.omitted p ((candidate_iff p c).mp hp) h]
  · intro hc
    constructor
    · intro r hr
      rw [hc _ ((candidate_iff _ _).mpr (hv.2.1 r hr).1), predicted_present hv.1 hr]
    · intro p hp h
      rw [hc _ ((candidate_iff _ _).mpr hp), predicted_absent h]

end Gruppen2048
