module

public import Gruppen2048.PcSquareLinear

/-!
# Anfangsstücke linearer Koordinatenwechsel

Eine lineare Abbildung `f` auf den Bitwörtern unterhalb von `2 ^ d` wird als
Wertetabelle aufgebaut. Das Anfangsstück der Länge `2 ^ (i + 1)` entsteht aus
dem Anfangsstück der Länge `2 ^ i`, indem man eine mit dem neuen Basisbild
`f (2 ^ i)` verschobene Kopie anhängt. Wegen der Injektivität kommt das neue
Basisbild im bisherigen Anfangsstück nicht vor.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die Wertetabelle von `f` auf den Bitwörtern unterhalb von `2 ^ i`. -/
def qPrefix (f : ℕ → ℕ) (i : ℕ) : List ℕ := (List.range (2 ^ i)).map f

/-- Verdoppelung einer Wertetabelle durch Anhängen der um `a` verschobenen
Kopie. -/
def qDouble (xs : List ℕ) (a : ℕ) : List ℕ := xs ++ xs.map (fun v => v ^^^ a)

/-! ### Hilfssätze über Zweierpotenzen -/

/-- Die nächste Zweierpotenz als Summe zweier gleicher Hälften. -/
private theorem qPrefix_two_pow_succ (i : ℕ) :
    (2 : ℕ) ^ (i + 1) = 2 ^ i + 2 ^ i := by
  have h : (2 : ℕ) ^ (i + 1) = 2 ^ i * 2 := by rw [pow_succ]
  omega

/-- Für `i < d` passen zwei Hälften der Länge `2 ^ i` unter `2 ^ d`. -/
private theorem qPrefix_two_pow_add_le {i d : ℕ} (hi : i < d) :
    (2 : ℕ) ^ i + 2 ^ i ≤ 2 ^ d := by
  have h1 : (2 : ℕ) ^ (i + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hi
  have h2 := qPrefix_two_pow_succ i
  omega

/-- Unterhalb von `2 ^ i` ist das exklusive Oder mit `2 ^ i` die Addition
von `2 ^ i`, denn die Bitmengen sind disjunkt. -/
private theorem qPrefix_xor_two_pow {i j : ℕ} (hj : j < 2 ^ i) :
    j ^^^ 2 ^ i = 2 ^ i + j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  rcases Nat.lt_trichotomy k i with hk | hk | hk
  · -- Niedrige Bits stammen allein von `j`
    have hne : i ≠ k := by omega
    have e1 : (2 ^ i + j).testBit k = j.testBit k := by
      apply Nat.testBit_two_pow_add_gt
      exact hk
    have e2 : (2 ^ i).testBit k = false := by
      first
        | exact Nat.testBit_two_pow_of_ne hne
        | simp [Nat.testBit_two_pow, hne]
    rw [e1, e2, Bool.xor_false]
  · -- Das Bit an der Stelle `i` wird umgeschaltet
    have e1 : (2 ^ i + j).testBit i = !(j.testBit i) := by
      apply Nat.testBit_two_pow_add_eq
    have e2 : (2 ^ i).testBit i = true := by
      apply Nat.testBit_two_pow_self
    rw [hk, e1, e2, Bool.xor_true]
  · -- Oberhalb von `i` verschwinden alle Bits
    have h1 : (2 : ℕ) ^ i + 2 ^ i ≤ 2 ^ k := qPrefix_two_pow_add_le hk
    have high : ∀ x : ℕ, x < 2 ^ k → x.testBit k = false := by
      intro x hx
      first
        | exact Nat.testBit_lt_two_pow hx
        | simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
    have e1 : (2 ^ i + j).testBit k = false := high _ (by omega)
    have e2 : (2 ^ i).testBit k = false := high _ (by omega)
    have e3 : j.testBit k = false := high _ (by omega)
    rw [e1, e2, e3, Bool.xor_false]

/-! ### Aufbau der Wertetabelle -/

/-- Das nächste Anfangsstück entsteht durch Verdoppelung mit dem Bild des
neuen Basisworts `2 ^ i`. -/
theorem QuotLinear.prefix_succ {d : ℕ} {f : ℕ → ℕ} (h : QuotLinear d f)
    {i : ℕ} (hi : i < d) :
    qPrefix f (i + 1) = qDouble (qPrefix f i) (f (2 ^ i)) := by
  have hpow : (2 : ℕ) ^ i + 2 ^ i ≤ 2 ^ d := qPrefix_two_pow_add_le hi
  -- Die obere Hälfte ist die verschobene untere Hälfte
  have hupper :
      ((List.range (2 ^ i)).map (fun j => 2 ^ i + j)).map f =
        ((List.range (2 ^ i)).map f).map (fun v => v ^^^ f (2 ^ i)) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' : j < 2 ^ i := List.mem_range.mp hj
    have hjd : j < 2 ^ d := by omega
    have hid : 2 ^ i < 2 ^ d := by omega
    show f (2 ^ i + j) = f j ^^^ f (2 ^ i)
    rw [← qPrefix_xor_two_pow hj']
    exact h.add j hjd (2 ^ i) hid
  unfold qPrefix qDouble
  rw [qPrefix_two_pow_succ i, List.range_add, List.map_append, hupper]

/-- Das Bild des neuen Basisworts kommt im bisherigen Anfangsstück nicht
vor. -/
theorem QuotLinear.prefix_fresh {d : ℕ} {f : ℕ → ℕ} (h : QuotLinear d f)
    {i : ℕ} (hi : i < d) :
    f (2 ^ i) ∉ qPrefix f i := by
  intro hmem
  unfold qPrefix at hmem
  obtain ⟨j, hj, hfj⟩ := List.mem_map.mp hmem
  have hj' : j < 2 ^ i := List.mem_range.mp hj
  have hpow : (2 : ℕ) ^ i + 2 ^ i ≤ 2 ^ d := qPrefix_two_pow_add_le hi
  have hjd : j < 2 ^ d := by omega
  have hid : 2 ^ i < 2 ^ d := by omega
  -- Die Injektivität erzwingt `j = 2 ^ i` im Widerspruch zur Schranke
  have heq : j = 2 ^ i := h.inj j hjd (2 ^ i) hid hfj
  omega

/-- Der Eintrag an der Stelle `j` der Wertetabelle ist `f j`. -/
theorem qPrefix_at {f : ℕ → ℕ} {i j : ℕ} (hj : j < 2 ^ i) :
    (qPrefix f i)[j]?.getD 0 = f j := by
  have e : (qPrefix f i)[j]? = some (f j) := by
    unfold qPrefix
    first
      | rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]
      | simp [hj]
  rw [e, Option.getD_some]

end Gruppen2048.PC
