module

public import Gruppen2048.PcLineOrbit

/-!
# Erreichbarkeitszertifikate für Wirkungstabellen auf Masken

Eine Liste `vs` von Masken wird in Vertreter `reps` und übrige Masken `rest`
zerlegt. Jede übrige Maske muss durch einen Tabelleneintrag aus einer bereits
erreichten Maske hervorgehen. Die Einträge bilden so einen Wald, dessen
Wurzeln die Vertreter sind. Eine Eigenschaft, die entlang aller Einträge
erhalten bleibt, trifft dann auf einen Vertreter zu, sobald sie auf irgendeine
Maske aus `vs` zutrifft.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Jede Maske der zweiten Liste wird der Reihe nach von einer schon
gesehenen Maske aus durch einen Tabelleneintrag erreicht. -/
def feeds (as : LineTable) : List ℕ → List ℕ → Bool
  | _, [] => true
  | seen, b :: bs =>
    (as.any fun a => a.any fun q => q.2 == b && seen.contains q.1) && feeds as (b :: seen) bs

/-- Zertifikat dafür, dass die Vertreter `reps` alle Masken aus `vs` erreichen. -/
def spans (vs : List ℕ) (as : LineTable) (reps rest : List ℕ) : Bool :=
  reps.all (vs.contains ·) && rest.all (vs.contains ·) &&
    vs.all (fun v => reps.contains v || rest.contains v) && feeds as reps rest

/-- Ein einzelner Schritt: Es gibt eine Kante von einer gesehenen Maske zur
nächsten Maske, und der Rest ist mit der erweiterten Liste zertifiziert. -/
theorem feeds_cons {as : LineTable} {seen bs : List ℕ} {b : ℕ}
    (h : feeds as seen (b :: bs) = true) :
    (∃ a ∈ as, ∃ q ∈ a, q.2 = b ∧ q.1 ∈ seen) ∧ feeds as (b :: seen) bs = true := by
  rw [feeds] at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨a, ha, h3⟩ := List.any_eq_true.mp h1
  obtain ⟨q, hq, h4⟩ := List.any_eq_true.mp h3
  obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp h4
  exact ⟨⟨a, ha, q, hq, by simpa using h5, by simpa using h6⟩, h2⟩

/-- Induktion über die Reihenfolge des Zertifikats: Führt jede gesehene Maske
auf einen Vertreter zurück, so auch jede danach erreichte Maske. -/
theorem feeds_sound {vs reps : List ℕ} {as : LineTable} {P : ℕ → Prop}
    (he : ∀ a ∈ as, ∀ q ∈ a, q.1 ∈ vs → q.2 ∈ vs → (P q.1 ↔ P q.2)) :
    ∀ rest seen : List ℕ, feeds as seen rest = true →
      (∀ v ∈ seen, v ∈ vs) → (∀ v ∈ rest, v ∈ vs) →
      (∀ v ∈ seen, P v → ∃ w ∈ reps, P w) →
      ∀ v ∈ rest, P v → ∃ w ∈ reps, P w := by
  intro rest
  induction rest with
  | nil =>
    intro seen _ _ _ _ v hv _
    cases hv
  | cons b bs ih =>
    intro seen hf hsv hrv hg
    obtain ⟨⟨a, ha, q, hq, hqb, hqs⟩, hf'⟩ := feeds_cons hf
    have hbv : b ∈ vs := hrv b (by simp)
    -- Die neue Maske erbt ihren Vertreter vom Anfang der Kante.
    have hb : P b → ∃ w ∈ reps, P w := by
      intro hp
      have e := he a ha q hq (hsv _ hqs) (by rw [hqb]; exact hbv)
      rw [hqb] at e
      exact hg _ hqs (e.mpr hp)
    have hsv' : ∀ v ∈ b :: seen, v ∈ vs := by
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · rw [h]
        exact hbv
      · exact hsv v h
    have hg' : ∀ v ∈ b :: seen, P v → ∃ w ∈ reps, P w := by
      intro v hv hp
      rcases List.mem_cons.mp hv with h | h
      · rw [h] at hp
        exact hb hp
      · exact hg v h hp
    intro v hv hp
    rcases List.mem_cons.mp hv with h | h
    · rw [h] at hp
      exact hb hp
    · exact ih (b :: seen) hf' hsv'
        (fun w hw => hrv w (List.mem_cons_of_mem _ hw)) hg' v h hp

/-- Zerlegung des Zertifikats in seine vier Aussagen. -/
theorem spans_parts {vs reps rest : List ℕ} {as : LineTable}
    (h : spans vs as reps rest = true) :
    (∀ v ∈ reps, v ∈ vs) ∧ (∀ v ∈ rest, v ∈ vs) ∧
      (∀ v ∈ vs, v ∈ reps ∨ v ∈ rest) ∧ feeds as reps rest = true := by
  unfold spans at h
  obtain ⟨h1, hf⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h2, hc⟩ := (Bool.and_eq_true _ _).mp h1
  obtain ⟨hr, hs⟩ := (Bool.and_eq_true _ _).mp h2
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, hf⟩
  · simpa using List.all_eq_true.mp hr v hv
  · simpa using List.all_eq_true.mp hs v hv
  · simpa using List.all_eq_true.mp hc v hv

/-- Die Vertreter eines Zertifikats liegen in der Maskenliste. -/
theorem spans_subset {vs reps rest : List ℕ} {as : LineTable}
    (h : spans vs as reps rest = true) : ∀ w ∈ reps, w ∈ vs :=
  (spans_parts h).1

/-- Korrektheit: Eine entlang der Tabelle invariante Eigenschaft, die auf eine
Maske zutrifft, trifft auch auf einen Vertreter zu. -/
theorem spans_sound {vs reps rest : List ℕ} {as : LineTable}
    (h : spans vs as reps rest = true)
    (P : ℕ → Prop)
    (he : ∀ a ∈ as, ∀ q ∈ a, q.1 ∈ vs → q.2 ∈ vs → (P q.1 ↔ P q.2)) :
    ∀ v ∈ vs, P v → ∃ w ∈ reps, P w := by
  obtain ⟨hr, hs, hc, hf⟩ := spans_parts h
  intro v hv hp
  rcases hc v hv with h' | h'
  · exact ⟨v, h', hp⟩
  · exact feeds_sound he rest reps hf hr hs (fun w hw hw' => ⟨w, hw, hw'⟩) v h' hp

/-- Für invariante Eigenschaften genügt die Suche unter den Vertretern. -/
theorem spans_exists_iff {vs reps rest : List ℕ} {as : LineTable}
    (h : spans vs as reps rest = true)
    (P : ℕ → Prop)
    (he : ∀ a ∈ as, ∀ q ∈ a, q.1 ∈ vs → q.2 ∈ vs → (P q.1 ↔ P q.2)) :
    (∃ v ∈ vs, P v) ↔ ∃ w ∈ reps, P w := by
  constructor
  · rintro ⟨v, hv, hp⟩
    exact spans_sound h P he v hv hp
  · rintro ⟨w, hw, hp⟩
    exact ⟨w, spans_subset h w hw, hp⟩

/-- Umkehrung von `LineActions.find`: Jede Tabellenzeile gehört zu einem
Erzeugerwechsel der Liste. -/
theorem LineActions.getAction {rs : Code} {gs : Moves} {as : LineTable}
    (h : LineActions rs gs as) {a : List (ℕ × ℕ)} (ha : a ∈ as) :
    ∃ g ∈ gs, LineAction rs g a := by
  unfold LineActions at h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hj' := hj.trans_eq h.length_eq.symm
  exact ⟨_, List.getElem_mem hj', h.get hj' hj⟩

end Gruppen2048.PC.Mark
