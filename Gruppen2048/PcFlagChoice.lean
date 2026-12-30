module

public import Gruppen2048.PcBasisCandidate

/-!
# Auswahl einer Fahnenbasis

Ein zweidimensionaler Unterraum über dem Körper mit zwei Elementen besitzt
genau drei Linien. Ist eine davon als `v` ausgezeichnet, so haben die beiden
anderen die Gestalt `b` und `v ^^^ b`. Die kleinere der beiden ergänzt `v`
zu einer normierten Basis. Es genügt daher, zu jeder ausgezeichneten Linie
nur die Ergänzungen `b` mit `b < v ^^^ b` aufzuzählen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Alle normierten Paare `[v,b]` mit fester erster Linie `v`. Von den beiden
Ergänzungen `b` und `v ^^^ b` wird nur die kleinere aufgenommen. -/
def flagRows (vs : List ℕ) (v : ℕ) : List (List ℕ) :=
  (vs.filter (fun b => decide (b < (v ^^^ b)))).map (fun b => [v,b])

/-- Beschreibung der Einträge der Fahnenliste. -/
theorem mem_flagRows {vs : List ℕ} {v : ℕ} {bs : List ℕ} :
    bs ∈ flagRows vs v ↔ ∃ b, b ∈ vs ∧ b < (v ^^^ b) ∧ [v,b] = bs := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    obtain ⟨hm,hlt⟩ := List.mem_filter.mp hb
    exact ⟨b,hm,of_decide_eq_true hlt,he⟩
  · rintro ⟨b,hm,hlt,he⟩
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hm,decide_eq_true hlt⟩,he⟩

/-- Zweimaliges Addieren derselben Linie hebt sich auf. -/
theorem flag_xor_cancel (v b : ℕ) : v ^^^ (v ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Eine wiederholungsfreie Liste mit mindestens zwei Einträgen enthält
einen Eintrag, der von einem vorgegebenen Wert verschieden ist. -/
theorem flag_exists_mem_ne (v : ℕ) :
    ∀ l : List ℕ, l.Nodup → 2 ≤ l.length → ∃ b, b ∈ l ∧ b ≠ v
  | [], _, hl => absurd hl (by simp)
  | [_], _, hl => absurd hl (by simp)
  | x :: y :: l, hn, _ => by
    have hxy : x ≠ y := by
      intro h
      exact (List.nodup_cons.mp hn).1 (by simp [h])
    by_cases hx : x = v
    · exact ⟨y,by simp,fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x,by simp,hx⟩

/-- Die nichtleeren Teilsummen eines Paares sind höchstens die beiden
Einträge selbst und ihre Summe. -/
theorem mem_tail_combos_pair {v b x : ℕ} (hx : x ∈ (combos [v,b]).tail) :
    x = v ∨ x = b ∨ x = v ^^^ b := by
  have h0 : ∀ u : ℕ, u ∈ combos [] → u = 0 := by
    intro u hu
    simpa [combos] using hu
  rw [tail_combos_cons_eq_append, List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨u,hu,rfl⟩
  · -- Die Summe verwendet `v` nicht.
    rw [tail_combos_cons_eq_append, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨u,hu,rfl⟩
    · simp [combos] at hx
    · obtain rfl := h0 u hu
      exact Or.inr (Or.inl (Nat.xor_zero b))
  · -- Die Summe verwendet `v`.
    rw [combos_cons_eq_append, List.mem_append, List.mem_map] at hu
    rcases hu with hu | ⟨w,hw,rfl⟩
    · obtain rfl := h0 u hu
      exact Or.inl (Nat.xor_zero v)
    · obtain rfl := h0 w hw
      exact Or.inr (Or.inr (congrArg (fun y => v ^^^ y) (Nat.xor_zero b)))

/-- Liegen beide Einträge eines Paares und ihre Summe im Raum der Familie `d`,
so liegen alle nichtleeren Teilsummen des Paares in diesem Raum. -/
theorem tail_combos_pair_subset {k : ℕ} {d : Fin k → ℕ} {v b : ℕ}
    (hv : v ∈ maskLines d) (hb : b ∈ maskLines d) (hc : v ^^^ b ∈ maskLines d) :
    ∀ x ∈ (combos [v,b]).tail, x ∈ maskLines d := by
  intro x hx
  rcases mem_tail_combos_pair hx with h | h | h
  · rw [h]
    exact hv
  · rw [h]
    exact hb
  · rw [h]
    exact hc

/-- Jede Ebene, die die ausgezeichnete Linie `v` enthält und deren Linien
alle in `vs` liegen, wird von einem Paar aus der Fahnenliste zu `v`
aufgespannt. -/
theorem chooseFlag {d : Fin 2 → ℕ} {v : ℕ} {vs : List ℕ} (hz : 0 ∉ maskLines d)
    (hv : v ∈ maskLines d) (hs : ∀ b ∈ maskLines d, b ∈ vs) :
    ∃ bs ∈ flagRows vs v, ∀ b ∈ (combos bs).tail, b ∈ maskLines d := by
  -- Unter den drei verschiedenen Linien gibt es eine von `v` verschiedene.
  have hl : (maskLines d).length + 1 = 2 ^ 2 := maskLines_length d
  have hl2 : 2 ≤ (maskLines d).length := by omega
  obtain ⟨b,hb,hbv⟩ := flag_exists_mem_ne v (maskLines d) (maskLines_nodup hz) hl2
  -- Die dritte Linie ist die Summe der beiden anderen.
  have hc : v ^^^ b ∈ maskLines d := maskLines_xor hv hb (Ne.symm hbv)
  have hcc : v ^^^ (v ^^^ b) = b := flag_xor_cancel v b
  -- Wären die beiden Ergänzungen gleich, so wäre `v` die Null.
  have hne : b ≠ v ^^^ b := by
    intro h
    have h0 : v = 0 := by
      calc
        v = v ^^^ (b ^^^ b) := by rw [Nat.xor_self b, Nat.xor_zero]
        _ = (v ^^^ b) ^^^ b := (Nat.xor_assoc v b b).symm
        _ = b ^^^ b := by rw [← h]
        _ = 0 := Nat.xor_self b
    rw [h0] at hv
    exact hz hv
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- Die Linie `b` ist die kleinere Ergänzung.
    exact ⟨[v,b],mem_flagRows.mpr ⟨b,hs b hb,hlt,rfl⟩,
      tail_combos_pair_subset hv hb hc⟩
  · -- Die Linie `v ^^^ b` ist die kleinere Ergänzung.
    have hlt : (v ^^^ b) < v ^^^ (v ^^^ b) := by
      rw [hcc]
      exact hgt
    have hd : v ^^^ (v ^^^ b) ∈ maskLines d := by
      rw [hcc]
      exact hb
    exact ⟨[v,v ^^^ b],mem_flagRows.mpr ⟨v ^^^ b,hs _ hc,hlt,rfl⟩,
      tail_combos_pair_subset hv hc hd⟩

end Gruppen2048.PC
