module

public import Gruppen2048.PcGraphComp
public import Gruppen2048.PcFrameRanks

/-! Gepackte Bitform der Graphen linearer Abbildungen.
Damit wird die Verträglichkeit mit Basiswechseln durch einen endlichen
Vergleich natürlicher Zahlen bezeugt, ohne Rechnungen im Körper. -/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-- Die `j`-te Graphspalte zum gepackten Parameter `x`. -/
def packedCol (x j : ℕ) : ℕ :=
  ((x >>> (3 * j)) &&& 7) ^^^ (if x.testBit 15 then 2 ^ (3 + j) else 0)

/-- Alle fünf Graphspalten zum gepackten Parameter `x`. -/
def packedCols (x : ℕ) : List ℕ := (List.range 5).map (packedCol x)

/-- Die Maske `7` wählt genau die unteren drei Bits aus. -/
theorem packed_mask_testBit :
    ∀ i : Fin 8, (7 : ℕ).testBit i.val = decide (i.val < 3) := by
  decide

/-- Bits einer bedingten Zweierpotenz. -/
theorem packed_ite_testBit (b : Bool) (n i : ℕ) :
    Nat.testBit (if b then 2 ^ n else 0) i = (b && decide (n = i)) := by
  cases b <;> simp [Nat.testBit_two_pow]

/-- Bitweise Beschreibung einer gepackten Spalte. -/
theorem testBit_packedCol (x j : ℕ) (i : Fin 8) :
    (packedCol x j).testBit i.val =
      ((x.testBit (3 * j + i.val) && decide (i.val < 3)) ^^
        (x.testBit 15 && decide (3 + j = i.val))) := by
  unfold packedCol
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    packed_ite_testBit, packed_mask_testBit i]

/-- Gleiche Bits ergeben gleiche entpackte Koordinaten. -/
theorem unpack_coord_eq {m n a b : ℕ} {i : Fin m} {k : Fin n}
    (h : a.testBit i.val = b.testBit k.val) : unpack m a i = unpack n b k := by
  simp only [unpack, h]

/-- Ein verschwindendes Bit ergibt die Koordinate null. -/
theorem unpack_coord_zero {m a : ℕ} {i : Fin m}
    (h : a.testBit i.val = false) : unpack m a i = 0 := by
  simp [unpack, h]

/-- Entpacken einer gepackten Spalte liefert die Graphspalte. -/
theorem unpack_packedCol (x : ℕ) (j : Fin 5) :
    unpack 8 (packedCol x j.val) = col (unpack 16 x) j := by
  funext i
  by_cases hi : i.val < 3
  · -- Untere drei Koordinaten: Einträge der linearen Abbildung.
    have hc : col (unpack 16 x) j i =
        unpack 16 x ⟨j.val * 3 + i.val, by omega⟩ := by
      unfold col
      rw [dif_pos hi]
    have hn : ¬ (3 + j.val = i.val) := by omega
    have hm : 3 * j.val + i.val = j.val * 3 + i.val := by omega
    rw [hc]
    apply unpack_coord_eq
    change _ = x.testBit (j.val * 3 + i.val)
    rw [testBit_packedCol, hm, decide_eq_true hi, decide_eq_false hn]
    simp
  · by_cases he : i.val = 3 + j.val
    · -- Diagonale Koordinate: der homogenisierende Parameter.
      have hc : col (unpack 16 x) j i = unpack 16 x 15 := by
        unfold col
        rw [dif_neg hi, if_pos he]
      rw [hc]
      apply unpack_coord_eq
      change _ = x.testBit 15
      rw [testBit_packedCol, decide_eq_false hi, decide_eq_true he.symm]
      simp
    · -- Alle übrigen Koordinaten verschwinden.
      have hc : col (unpack 16 x) j i = 0 := by
        unfold col
        rw [dif_neg hi, if_neg he]
      have hn : ¬ (3 + j.val = i.val) := fun h => he h.symm
      rw [hc]
      apply unpack_coord_zero
      rw [testBit_packedCol, decide_eq_false hi, decide_eq_false hn]
      simp

theorem packedCols_length (x : ℕ) : (packedCols x).length = 5 := by
  simp [packedCols]

/-- Zugriff auf eine Spalte der gepackten Liste. -/
theorem packedCols_get (x : ℕ) (j : Fin 5) :
    (packedCols x)[j.val]! = packedCol x j.val := by
  have hj : j.val < (packedCols x).length := by
    rw [packedCols_length]
    exact j.isLt
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp [packedCols]

/-- Die gepackte Anwendung berechnet die Auswertung des Graphen. -/
theorem unpack_graph (x v : ℕ) :
    unpack 8 (applyBits (packedCols x) v) = evalG (unpack 16 x) (unpack 5 v) := by
  rw [unpack_applyBits (packedCols_length x)]
  unfold evalG
  apply Finset.sum_congr rfl
  intro j _
  rw [packedCols_get, unpack_packedCol]

/-- Endliches Bitzertifikat für die Verträglichkeit dreier Matrizen
mit der Auswertung der Graphen. -/
theorem intertwines_bits {u t b : List ℕ} (hl : u.length = 8)
    (h : ∀ (i : Fin 16) (j : Fin 5), applyBits u (packedCol (2 ^ i.val) j.val) =
      applyBits (packedCols (t[i.val]!)) (b[j.val]!)) (x : Vec 16) (v : Vec 5) :
    bitMap 8 u (evalG x v) = evalG (bitMap 16 t x) (bitMap 5 b v) := by
  refine intertwines_matrices ?_ x v
  intro i j
  -- Einheitsvektoren sind entpackte Zweierpotenzen.
  rw [← unpack_pow i, ← unpack_packedCol, bitMap_unpack hl]
  exact (congrArg (unpack 8) (h i j)).trans (unpack_graph _ _)

end Gruppen2048.PC.Graph
