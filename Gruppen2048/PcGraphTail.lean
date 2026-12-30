module

public import Gruppen2048.PcGraphCols
public import Gruppen2048.PcVectorCover
public import Gruppen2048.PcKernel

/-!
# Kombinationen der Zeilenmasken eines Graphen

Die Kombinationen der fünf Zeilenmasken eines Graphen sind genau die Masken
der Bilder aller Vektoren der Dimension fünf. Das erste Element der Liste
gehört zum Nullvektor. Der Rest der Liste beschreibt daher genau die Bilder
der von null verschiedenen Vektoren.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Gruppen2048.PC.Plane

/-! ## Die Standardspalten -/

/-- Die Masken der fünf Einheitsvektoren. -/
def stdCols : List ℕ := [1, 2, 4, 8, 16]

/-- Die Standardspalten sind die Zweierpotenzen mit Exponenten unterhalb von fünf. -/
theorem stdCols_eq :
    stdCols = (List.finRange 5).map (fun j : Fin 5 => 2 ^ j.val) := by
  rfl

/-- Nach dem ersten Element enthalten die Kombinationen der Standardspalten
genau die Zahlen von 1 bis 31. -/
theorem mem_tail_combos_stdCols (n : ℕ) :
    n ∈ (combos stdCols).tail ↔ 1 ≤ n ∧ n < 32 := by
  constructor
  · intro hn
    have h : ∀ m ∈ (combos stdCols).tail, 1 ≤ m ∧ m < 32 := by
      decide +kernel
    exact h n hn
  · rintro ⟨h1, h2⟩
    have h : ∀ m : Fin 32, 1 ≤ m.val → m.val ∈ (combos stdCols).tail := by
      decide +kernel
    exact h ⟨n, h2⟩ h1

/-! ## Entpacken kleiner Zahlen -/

/-- Eine Zweierpotenz wird zu einem Einheitsvektor entpackt. -/
theorem unpack_two_pow_unit {d : ℕ} (i : Fin d) : unpack d (2 ^ i.val) = unit i := by
  exact unpack_pow i

/-- Jede Zahl von 1 bis 31 wird zu einem von null verschiedenen Vektor entpackt. -/
theorem unpack_five_ne_zero {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 32) :
    unpack 5 n ≠ 0 := by
  -- Mindestens eines der fünf untersten Bits ist gesetzt.
  have h : ∀ m : Fin 32, 1 ≤ m.val → ∃ i : Fin 5, m.val.testBit i.val = true := by
    decide +kernel
  obtain ⟨i, hi⟩ := h ⟨n, h2⟩ h1
  have hb : n.testBit i.val = true := hi
  intro h0
  have hz := congrFun h0 i
  change (if n.testBit i.val = true then (1 : F) else 0) = 0 at hz
  rw [hb] at hz
  exact absurd hz (by decide)

/-! ## Die additive Abbildung zu einem Graphen -/

/-- Die Maske des Bildes desjenigen Vektors, dessen Koordinaten die Bits von `n` sind. -/
def rowValue (bs : List ℕ) (x : Vec 16) (n : ℕ) : ℕ :=
  encode bs (evalG x (unpack 5 n))

theorem rowValue_zero {bs : List ℕ} (hl : bs.length = 8) (x : Vec 16) :
    rowValue bs x 0 = 0 := by
  unfold rowValue
  rw [unpack_zero, evalG_zero, encode_zero bs hl]

theorem rowValue_xor {bs : List ℕ} (hl : bs.length = 8) (x : Vec 16) (u v : ℕ) :
    rowValue bs x (u ^^^ v) = rowValue bs x u ^^^ rowValue bs x v := by
  unfold rowValue
  rw [unpack_xor, evalG_add, encode_add hl]

/-- Auf den Zweierpotenzen entstehen die Masken der Spalten. -/
theorem rowValue_two_pow (bs : List ℕ) (x : Vec 16) (j : Fin 5) :
    rowValue bs x (2 ^ j.val) = encode bs (col x j) := by
  unfold rowValue
  rw [unpack_two_pow_unit, evalG_unit]

/-- Die Zeilenmasken sind die Bilder der Standardspalten. -/
theorem rowBits_eq_map (bs : List ℕ) (x : Vec 16) :
    rowBits bs x = stdCols.map (rowValue bs x) := by
  rw [stdCols_eq, List.map_map]
  unfold rowBits
  apply List.map_congr_left
  intro j _
  exact (rowValue_two_pow bs x j).symm

/-! ## Kombinationen der Zeilenmasken -/

/-- Das Entfernen des ersten Elements vertauscht mit dem Anwenden einer Funktion. -/
theorem tail_map_eq (f : ℕ → ℕ) (l : List ℕ) : (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

/-- Die Kombinationen der Zeilenmasken sind die Bilder der Standardkombinationen. -/
theorem combos_rowBits {bs : List ℕ} (hl : bs.length = 8) (x : Vec 16) :
    combos (rowBits bs x) = (combos stdCols).map (rowValue bs x) := by
  rw [rowBits_eq_map]
  exact combos_map (rowValue bs x) (rowValue_zero hl x) (rowValue_xor hl x) stdCols

theorem tail_combos_rowBits {bs : List ℕ} (hl : bs.length = 8) (x : Vec 16) :
    (combos (rowBits bs x)).tail = (combos stdCols).tail.map (rowValue bs x) := by
  rw [combos_rowBits hl x, tail_map_eq]

/-- Ohne das erste Element bestehen die Kombinationen der Zeilenmasken genau aus
den Masken der Bilder aller von null verschiedenen Vektoren. -/
theorem row_mem {bs : List ℕ} (hl : bs.length = 8) (x : Vec 16) (a : ℕ) :
    a ∈ (combos (rowBits bs x)).tail ↔
      ∃ v : Vec 5, v ≠ 0 ∧ encode bs (evalG x v) = a := by
  rw [tail_combos_rowBits hl x, List.mem_map]
  constructor
  · rintro ⟨n, hn, hna⟩
    obtain ⟨h1, h2⟩ := (mem_tail_combos_stdCols n).mp hn
    exact ⟨unpack 5 n, unpack_five_ne_zero h1 h2, hna⟩
  · rintro ⟨v, hv, hva⟩
    obtain ⟨n, hn, hnv⟩ := exists_unpack_lt v
    -- Die Zahl null scheidet aus, weil sie den Nullvektor liefert.
    have h0 : n ≠ 0 := by
      intro hz
      apply hv
      rw [← hnv, hz, unpack_zero]
    have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
    have h2 : n < 32 := by
      simpa using hn
    refine ⟨n, (mem_tail_combos_stdCols n).mpr ⟨h1, h2⟩, ?_⟩
    unfold rowValue
    rw [hnv]
    exact hva

end Gruppen2048.PC.Graph
