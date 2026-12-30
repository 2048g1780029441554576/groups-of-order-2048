module

public import Gruppen2048.PcKernel
public import Gruppen2048.PcCoboundary

/-!
# Normierung der Hebungen bei zentralen Erweiterungen

Die Bilder der Standardbasis unter `delta` spannen sämtliche Änderungen
der Relationsbits auf. Durch Gauß-Elimination wählen wir Pivotpositionen.
Jede Maske kann durch Änderung der Hebungen an diesen Stellen auf null
gebracht werden. Daher dürfen die entsprechenden Einheitszeilen direkt
zum linearen Gleichungssystem hinzugefügt werden.
-/

@[expose] public section

namespace Gruppen2048.PC

namespace Normalization

/-- Elimination einer Einzelposition ohne Paritätsberechnung. -/
def elim (i a b : ℕ) : ℕ := if b.testBit i then a ^^^ b else b

/-- Führende Bits eines Erzeugendensystems. Die Anzahl der Schritte ist
durch die Länge der Eingabeliste beschränkt. -/
def pivotList : ℕ → List ℕ → List ℕ
  | 0, _ | _, [] => []
  | n+1, a :: as =>
    if a = 0 then pivotList n as
    else a.log2 :: pivotList n (as.map (elim a.log2 a))

theorem mem_elim {a : ℕ} (ha : a ≠ 0) (as : List ℕ) (d : ℕ) :
    d ∈ combos (as.map (elim a.log2 a)) ↔
      d ∈ combos (a :: as) ∧ d.testBit a.log2 = false := by
  have he : elim a.log2 a = kernelElim (2 ^ a.log2) a := by
    funext b
    simp only [elim, kernelElim, parity_unit]
  rw [he, ← kernelStep_of_true as ((parity_unit a.log2 a).trans (Nat.testBit_log2 ha)),
    mem_combos_kernelStep, parity_unit]

private theorem toggle {a d : ℕ} {as : List ℕ} (hd : d ∈ combos (a :: as)) :
    a ^^^ d ∈ combos (a :: as) := by
  rw [mem_combos_cons] at hd ⊢
  rcases hd with hd | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨d, hd, rfl⟩
  · rw [kernel_xor_cancel]
    exact Or.inl hy

private theorem zero_mem (l : List ℕ) : 0 ∈ combos l := by
  induction l with
  | nil => simp [combos]
  | cons a l ih => exact (mem_combos_cons _ _ _).mpr (Or.inl ih)

theorem normalize (n : ℕ) (gs : List ℕ) (bits : ℕ) :
    ∃ d ∈ combos gs, ∀ i ∈ pivotList n gs, (bits ^^^ d).testBit i = false := by
  induction n generalizing gs bits with
  | zero =>
    exact ⟨0, zero_mem gs, by simp [pivotList]⟩
  | succ n ih =>
    cases gs with
    | nil => exact ⟨0, by simp [combos], by simp [pivotList]⟩
    | cons a as =>
      rw [pivotList]
      split
      · obtain ⟨d, hd, hh⟩ := ih as bits
        exact ⟨d, (mem_combos_cons _ _ _).mpr (Or.inl hd), hh⟩
      next ha =>
        cases h : bits.testBit a.log2 with
        | false =>
          obtain ⟨d, hd, hh⟩ := ih (as.map (elim a.log2 a)) bits
          obtain ⟨hm, hz⟩ := (mem_elim ha as d).mp hd
          exact ⟨d, hm, List.forall_mem_cons.mpr ⟨by rw [Nat.testBit_xor, h, hz]; rfl, hh⟩⟩
        | true =>
          obtain ⟨d, hd, hh⟩ := ih (as.map (elim a.log2 a)) (bits ^^^ a)
          obtain ⟨hm, hz⟩ := (mem_elim ha as d).mp hd
          refine ⟨a ^^^ d, toggle hm, List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
          · rw [Nat.testBit_xor, Nat.testBit_xor, h, Nat.testBit_log2 ha, hz]; rfl
          · rw [← Nat.xor_assoc]
            exact hh

/-- Eine Kombination ohne gesetztes Pivotbit ist der Nullvektor. -/
theorem eq_zero {n d : ℕ} {gs : List ℕ} (hl : gs.length = n)
    (hd : d ∈ combos gs) (hz : ∀ i ∈ pivotList n gs, d.testBit i = false) : d = 0 := by
  induction n generalizing gs with
  | zero =>
    have : gs = [] := by simpa using hl
    simpa [this, combos] using hd
  | succ n ih =>
    cases gs with
    | nil => simp at hl
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [pivotList] at hz
      split at hz
      next ha =>
        subst a
        apply ih hl _ hz
        simpa [mem_combos_cons] using hd
      next ha =>
        obtain ⟨h0, ht⟩ := List.forall_mem_cons.mp hz
        exact ih (by rw [List.length_map, hl]) ((mem_elim ha as d).mpr ⟨hd, h0⟩) ht

end Normalization

/-- Die zu löschenden Relationsbits in Eliminationsreihenfolge. -/
def pivots (rs : Code) : List ℕ :=
  Normalization.pivotList rs.length ((kernelBasis rs.length).map (delta rs))

theorem normalize_bits_lt (rs : Code) (bits : ℕ) :
    ∃ change < 2 ^ rs.length, ∀ i ∈ pivots rs, (bits ^^^ delta rs change).testBit i = false := by
  obtain ⟨d, hd, hh⟩ := Normalization.normalize rs.length
    ((kernelBasis rs.length).map (delta rs)) bits
  rw [combos_map _ (delta_zero rs) (delta_xor rs), List.mem_map] at hd
  obtain ⟨ch, hm, rfl⟩ := hd
  exact ⟨ch, (mem_combos_kernelBasis _ _).mp hm, hh⟩

theorem normalize_bits (rs : Code) (bits : ℕ) :
    ∃ change : ℕ, ∀ i ∈ pivots rs, (bits ^^^ delta rs change).testBit i = false := by
  obtain ⟨ch, _, h⟩ := normalize_bits_lt rs bits
  exact ⟨ch, h⟩

variable {rs : Code} {bits : ℕ} {G : Type} [Group G] {ys : List G} {z : G}

/-- Die Normalisierung braucht nur eine andere Wahl der Hebungen. -/
theorem Presents.normalize (hp : Presents (liftCode rs bits) (ys ++ [z]))
    (hb : Bounded rs) (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1) :
    ∃ change < 2 ^ rs.length,
      (∀ i ∈ pivots rs, (bits ^^^ delta rs change).testBit i = false) ∧
      Presents (liftCode rs (bits ^^^ delta rs change)) (PC.modify ys z change ++ [z]) := by
  obtain ⟨ch, hl, hh⟩ := normalize_bits_lt rs bits
  exact ⟨ch, hl, hh, hp.modify hb hc hz ch⟩

namespace Normalization

private theorem parity_low {a u n : ℕ} (ha : a < 2 ^ n)
    (hu : ∀ i < n, u.testBit i = false) : parity (a &&& u) = false := by
  have he : a &&& u = 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    by_cases hi : i < n
    · simp [hu i hi]
    · have h : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow h]
  rw [he, parity_zero]

private theorem low_tail {u n : ℕ} (hu : ∀ i < n + 1, u.testBit i = false) :
    ∀ i < n, (u >>> 1).testBit i = false := by
  intro i hi
  rw [Nat.testBit_shiftRight]
  exact hu _ (by omega)

private theorem images_zero {as : List ℕ} {u v n : ℕ} (ha : ∀ a ∈ as, a < 2 ^ n)
    (hu : ∀ i < n, u.testBit i = false) (hv : ∀ i < as.length, v.testBit i = false) :
    deltaImages as u v 0 = 0 := by
  induction as generalizing v with
  | nil => rfl
  | cons a as ih =>
    rw [List.forall_mem_cons] at ha
    rw [deltaImages, parity_low ha.1 hu, hv 0 (by simp), ih ha.2 (low_tail hv)]
    rfl

theorem delta_vanish (hb : Bounded rs) (change : ℕ)
    (hz : ∀ i < rs.length, change.testBit i = false) : delta rs change = 0 := by
  induction rs generalizing change with
  | nil => rfl
  | cons r rs ih =>
    have ht := low_tail (n := rs.length) hz
    simp only [delta]
    rw [ih hb.1 _ ht, parity_low hb.2.2.1 ht,
      images_zero hb.2.2.2 ht (by rwa [hb.2.1])]
    rfl

end Normalization

private theorem eq_of_xor_zero {u v : ℕ} (h : u ^^^ v = 0) : u = v := by
  simpa only [h, Nat.xor_zero] using kernel_xor_cancel u v

/-- Nur die Änderungen an den vorhandenen Erzeugern haben einen Einfluss. -/
theorem delta_mod (hb : Bounded rs) (change : ℕ) :
    delta rs (change % 2 ^ rs.length) = delta rs change := by
  apply eq_of_xor_zero
  rw [← delta_xor]
  apply Normalization.delta_vanish hb
  intro i hi
  simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, hi]

theorem delta_eq_zero_of_normal (hb : Bounded rs) (change : ℕ)
    (hz : ∀ i ∈ pivots rs, (delta rs change).testBit i = false) : delta rs change = 0 := by
  refine Normalization.eq_zero (gs := (kernelBasis rs.length).map (delta rs))
    (n := rs.length) (by simp [kernelBasis]) ?_ hz
  rw [combos_map _ (delta_zero rs) (delta_xor rs), List.mem_map]
  exact ⟨_, (mem_combos_kernelBasis _ _).mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
    delta_mod hb change⟩

/-- Pro Nebenklasse der Änderungen gibt es genau eine normierte Bitmaske.
Verschiedene Änderungen dürfen dieselbe Maske liefern. -/
theorem normalize_unique (hb : Bounded rs) (bits u v : ℕ)
    (hu : ∀ i ∈ pivots rs, (bits ^^^ delta rs u).testBit i = false)
    (hv : ∀ i ∈ pivots rs, (bits ^^^ delta rs v).testBit i = false) :
    bits ^^^ delta rs u = bits ^^^ delta rs v := by
  apply eq_of_xor_zero
  rw [kernel_xor_pair, ← delta_xor]
  apply delta_eq_zero_of_normal hb
  intro i hi
  rw [delta_xor, ← kernel_xor_pair bits, Nat.testBit_xor, hu i hi, hv i hi]
  rfl

namespace Normalization

theorem pivot_witness (n : ℕ) (gs : List ℕ) (i : ℕ) (hi : i ∈ pivotList n gs) :
    ∃ d ∈ combos gs, d.testBit i = true := by
  induction n generalizing gs with
  | zero => simp [pivotList] at hi
  | succ n ih =>
    cases gs with
    | nil => simp [pivotList] at hi
    | cons a as =>
      rw [pivotList] at hi
      split at hi
      · obtain ⟨d, hd, he⟩ := ih _ hi
        exact ⟨d, (mem_combos_cons _ _ _).mpr (Or.inl hd), he⟩
      next ha =>
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨a, (mem_combos_cons _ _ _).mpr (Or.inr ⟨0, zero_mem as, Nat.xor_zero a⟩),
            Nat.testBit_log2 ha⟩
        · obtain ⟨d, hd, he⟩ := ih _ hi
          exact ⟨d, ((mem_elim ha as d).mp hd).1, he⟩

theorem pivotList_nodup (n : ℕ) (gs : List ℕ) : (pivotList n gs).Nodup := by
  induction n generalizing gs with
  | zero => simp [pivotList]
  | succ n ih =>
    cases gs with
    | nil => simp [pivotList]
    | cons a as =>
      rw [pivotList]
      split
      · exact ih _
      next ha =>
        refine List.nodup_cons.mpr ⟨?_, ih _⟩
        intro hi
        obtain ⟨d, hd, he⟩ := pivot_witness _ _ _ hi
        rw [((mem_elim ha as d).mp hd).2] at he
        contradiction

end Normalization

theorem pivots_nodup (rs : Code) : (pivots rs).Nodup :=
  Normalization.pivotList_nodup _ _

theorem pivots_lt {i : ℕ} (hi : i ∈ pivots rs) : i < liftSize rs := by
  obtain ⟨d, hd, he⟩ := Normalization.pivot_witness _ _ _ hi
  rw [combos_map _ (delta_zero rs) (delta_xor rs), List.mem_map] at hd
  obtain ⟨ch, _, rfl⟩ := hd
  by_contra! h
  exact ((Nat.pow_le_pow_right (by decide) h).trans (Nat.ge_two_pow_of_testBit he)).not_gt
    (delta_lt rs ch)

end Gruppen2048.PC
