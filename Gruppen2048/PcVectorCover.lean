module

public import Gruppen2048.PcFrameTable
public import Gruppen2048.PcMaskEncode

/-!
# Zertifikate für die Überdeckung aller Vektoren

Eine Liste `w` von Paaren `(r, i)` bezeugt, dass jeder von null verschiedene
Vektor das Bild eines Vertreters unter einer Matrix der Familie ist. Der
Eintrag an der Stelle `k` gehört dabei zum gepackten Vektor `k + 1`. Die Prüfung
lässt sich mit `coverCheck_append` in Abschnitte zerlegen.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Prüft fortlaufend ab `a`, ob jeder Eintrag `(r, i)` einen zulässigen Vertreter `r`
und einen zulässigen Index `i` enthält und die Matrix `i` den Vertreter auf die
laufende Zahl abbildet. -/
def coverCheck (n : ℕ) (ms : List (List ℕ)) (reps : List ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | a, (r,i)::rest => ((reps.contains r && decide (i < n)) && (applyBits ms[i]! r == a)) &&
      coverCheck n ms reps (a+1) rest

/-! ### Zerlegung in Abschnitte -/

/-- Die Prüfung einer Verkettung zerfällt in die Prüfungen der beiden Teile. -/
theorem coverCheck_append (n : ℕ) (ms : List (List ℕ)) (reps : List ℕ) (a : ℕ)
    (us vs : List (ℕ × ℕ)) :
    coverCheck n ms reps a (us ++ vs) =
      (coverCheck n ms reps a us && coverCheck n ms reps (a+us.length) vs) := by
  induction us generalizing a with
  | nil => simp [coverCheck]
  | cons p us ih =>
    obtain ⟨r, i⟩ := p
    have hlen : a + ((r,i)::us).length = (a + 1) + us.length := by
      rw [List.length_cons]
      omega
    rw [hlen, List.cons_append]
    simp only [coverCheck, ih, Bool.and_assoc]

/-- Zwei erfolgreich geprüfte, aneinander anschließende Abschnitte ergeben zusammen
wieder einen erfolgreich geprüften Abschnitt. -/
theorem coverCheck_join {n : ℕ} {ms : List (List ℕ)} {reps : List ℕ} {a : ℕ}
    {us vs : List (ℕ × ℕ)} (hu : coverCheck n ms reps a us = true)
    (hv : coverCheck n ms reps (a+us.length) vs = true) :
    coverCheck n ms reps a (us ++ vs) = true := by
  rw [coverCheck_append, Bool.and_eq_true]
  exact ⟨hu, hv⟩

/-! ### Korrektheit -/

/-- Eine erfolgreiche Prüfung ab `a` überdeckt alle Zahlen in `[a, a + w.length)`. -/
theorem coverCheck_entry {n : ℕ} {ms : List (List ℕ)} {reps : List ℕ}
    {w : List (ℕ × ℕ)} {a k : ℕ} (hc : coverCheck n ms reps a w = true)
    (ha : a ≤ k) (hk : k < a + w.length) :
    ∃ r ∈ reps, ∃ i : ℕ, i < n ∧ applyBits ms[i]! r = k := by
  induction w generalizing a with
  | nil =>
    rw [List.length_nil] at hk
    omega
  | cons p rest ih =>
    obtain ⟨r, i⟩ := p
    rw [List.length_cons] at hk
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨hr, hi⟩, he⟩, ht⟩ := hc
    by_cases h : a = k
    · have hm : r ∈ reps := by simpa using hr
      exact ⟨r, hm, i, hi, he.trans h⟩
    · exact ih ht (by omega) (by omega)

/-- Jeder Vektor der Dimension `d` entsteht durch Entpacken einer Zahl unterhalb von `2 ^ d`. -/
theorem exists_unpack_lt {d : ℕ} (x : Vec d) : ∃ k : ℕ, k < 2 ^ d ∧ unpack d k = x := by
  refine ⟨coords x % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d), ?_⟩
  refine Eq.trans ?_ (unpack_coords x)
  funext i
  -- Die Reduktion modulo 2 ^ d verändert die Bits unterhalb von d nicht.
  have hb : (coords x % 2 ^ d).testBit i.val = (coords x).testBit i.val := by
    rw [Nat.testBit_mod_two_pow]
    simp
  change (if (coords x % 2 ^ d).testBit i.val = true then (1 : F) else 0) =
    (if (coords x).testBit i.val = true then (1 : F) else 0)
  rw [hb]

/-- Korrektheit des Zertifikats: Jeder von null verschiedene Vektor ist das Bild eines
Vertreters unter einer Matrix der Familie. -/
theorem coverCheck_sound {n d : ℕ} {ms : List (List ℕ)} {reps : List ℕ} {w : List (ℕ × ℕ)}
    (hl : ms.length = n) (hv : ms.all (matrixValid d) = true) (hw : w.length + 1 = 2 ^ d)
    (hc : coverCheck n ms reps 1 w = true) (x : Vec d) (hx : x ≠ 0) :
    ∃ r ∈ reps, ∃ i : Fin n, family d n ms i (unpack d r) = x := by
  obtain ⟨k, hkd, hk⟩ := exists_unpack_lt x
  have hk0 : k ≠ 0 := by
    intro h0
    apply hx
    rw [← hk, h0, unpack_zero]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hk2 : k < 1 + w.length := by
    rw [Nat.add_comm, hw]
    exact hkd
  obtain ⟨r, hr, i, hi, he⟩ := coverCheck_entry hc hk1 hk2
  have hil : i < ms.length := by
    rw [hl]
    exact hi
  have hm : (ms[i]!).length = d := (matrixValid_spec (matrixValid_entry hv hil)).1
  refine ⟨r, hr, ⟨i, hi⟩, ?_⟩
  change bitMap d ms[i]! (unpack d r) = x
  rw [bitMap_unpack hm, he, hk]

end Gruppen2048.PC.Plane
