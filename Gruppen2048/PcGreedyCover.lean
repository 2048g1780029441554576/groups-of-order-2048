module

public import Gruppen2048.PcGreedyDefs
public import Gruppen2048.PcGreedyStep

/-!
# Abdeckung durch die gierige Basisaufzählung

Zu jedem zulässigen Unterraum wird schrittweise die kanonische Basis
aufgebaut: In jedem Schritt kommt die kleinste Maske hinzu, die noch keine
Kombination der bisherigen Vektoren ist. Eine Längenabschätzung zeigt, dass
es eine solche Maske gibt, solange weniger als k Vektoren gewählt sind.
Jeder Zwischenstand liegt in der Aufzählung `greedyBases`. Diese darf auch
unzulässige Listen enthalten; behauptet wird nur die Abdeckung.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die leere Liste ist ein kanonischer Anfang jeder Maskenliste. -/
theorem prefixOfLines_nil (l : List ℕ) : PrefixOfLines l [] := by
  unfold PrefixOfLines
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    cases ha
  · intro a ha
    cases ha
  · intro x hx
    simp [combos] at hx

/-- Weniger als k Vektoren haben weniger nichtleere Kombinationen,
als ein Raum mit k Basisvektoren Masken besitzt. -/
theorem tail_combos_length_lt_maskLines {k : ℕ} (d : Fin k → ℕ) {bs : List ℕ}
    (hb : bs.length < k) : (combos bs).tail.length < (maskLines d).length := by
  have h1 := maskLines_length d
  have h2 := combos_length bs
  rw [combos_eq_zero_cons_tail, List.length_cons] at h2
  have h3 : 2 ^ bs.length < 2 ^ k := Nat.pow_lt_pow_right (by omega) hb
  omega

/-- Zu weniger als k Vektoren gibt es eine kleinste Maske des Raums,
die keine Kombination dieser Vektoren ist. -/
theorem exists_least_line_not_mem_combos {k : ℕ} {d : Fin k → ℕ}
    (hz : 0 ∉ maskLines d) {bs : List ℕ} (hb : bs.length < k) :
    ∃ a ∈ maskLines d, a ∉ combos bs ∧
      ∀ x ∈ maskLines d, x ∉ combos bs → a ≤ x := by
  obtain ⟨a, ha, haF, hmin⟩ :=
    exists_least_not_mem (maskLines_nodup hz) (tail_combos_length_lt_maskLines d hb)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    exact hz ha
  refine ⟨a, ha, ?_, ?_⟩
  · intro hm
    rw [combos_eq_zero_cons_tail, List.mem_cons] at hm
    exact hm.elim ha0 haF
  · intro x hx hxf
    exact hmin x hx (fun ht => hxf (List.mem_of_mem_tail ht))

/-- Für jedes n ≤ k enthält die n-te Stufe der Aufzählung einen
kanonischen Anfang der Länge n des gegebenen Raums. -/
theorem greedyBases_prefix {vs : List ℕ} {k : ℕ} (d : Fin k → ℕ)
    (hz : 0 ∉ maskLines d) (hv : ∀ a ∈ maskLines d, a ∈ vs) (n : ℕ) (hn : n ≤ k) :
    ∃ bs ∈ greedyBases vs n, bs.length = n ∧ PrefixOfLines (maskLines d) bs := by
  induction n with
  | zero =>
    exact ⟨[], by simp [greedyBases], rfl, prefixOfLines_nil _⟩
  | succ n ih =>
    obtain ⟨bs, hb, hl, hp⟩ := ih (by omega)
    obtain ⟨a, ha, hf, hmin⟩ :=
      exists_least_line_not_mem_combos hz (bs := bs) (by omega)
    obtain ⟨hg, hp'⟩ := prefix_next hp hz
      (fun x hx y hy hne => maskLines_xor hx hy hne) hv a ha hf hmin
    refine ⟨a :: bs, ?_, by rw [List.length_cons, hl], hp'⟩
    show a :: bs ∈ (greedyBases vs n).flatMap (growGreedy vs)
    exact List.mem_flatMap.mpr ⟨bs, hb, hg⟩

/-- Ein kanonischer Anfang der vollen Länge k erzeugt genau die
Masken des Raums. -/
theorem mem_tail_combos_iff_of_prefix {k : ℕ} {d : Fin k → ℕ}
    (hz : 0 ∉ maskLines d) {bs : List ℕ} (hl : bs.length = k)
    (hp : PrefixOfLines (maskLines d) bs) (x : ℕ) :
    x ∈ (combos bs).tail ↔ x ∈ maskLines d := by
  have hs : ∀ y ∈ (combos bs).tail, y ∈ maskLines d := hp.2.2
  constructor
  · exact hs x
  · intro hx
    apply Classical.byContradiction
    intro hn
    have h0 : 0 ∉ (combos bs).tail := fun h => hz (hs 0 h)
    have hnd : (x :: (combos bs).tail).Nodup :=
      List.nodup_cons.mpr ⟨hn, ((combos_nodup_iff bs).mpr h0).tail⟩
    have hsub : ∀ y ∈ x :: (combos bs).tail, y ∈ maskLines d := by
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · rw [h]
        exact hx
      · exact hs y h
    have hle := triple_length_le_of_nodup hnd hsub
    rw [List.length_cons] at hle
    have h1 := maskLines_length d
    have h2 := combos_length bs
    rw [combos_eq_zero_cons_tail, List.length_cons, hl] at h2
    omega

/-- Die k-te Stufe enthält zu jedem zulässigen Raum eine Basis der
Länge k, deren nichtleere Kombinationen genau seine Masken sind. -/
theorem greedyBases_exists_span {vs : List ℕ} {k : ℕ} (d : Fin k → ℕ)
    (hz : 0 ∉ maskLines d) (hv : ∀ a ∈ maskLines d, a ∈ vs) :
    ∃ bs ∈ greedyBases vs k, bs.length = k ∧
      ∀ x, x ∈ (combos bs).tail ↔ x ∈ maskLines d := by
  obtain ⟨bs, hb, hl, hp⟩ := greedyBases_prefix d hz hv k (Nat.le_refl k)
  exact ⟨bs, hb, hl, mem_tail_combos_iff_of_prefix hz hl hp⟩

/-- Die gierige Aufzählung deckt alle zulässigen Räume ab. -/
theorem greedyBases_cover (vs : List ℕ) (k : ℕ) :
    BasisCover k vs (greedyBases vs k) := by
  intro d hz hv
  obtain ⟨bs, hb, _, hp⟩ := greedyBases_prefix d hz hv k (Nat.le_refl k)
  exact ⟨bs, hb, hp.1⟩

end Gruppen2048.PC
