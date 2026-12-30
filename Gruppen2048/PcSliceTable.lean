module

public import Gruppen2048.PcSliceRank

/-! Berechenbare Summen von Fixvektoranzahlen außerhalb einer
Koordinatenhyperebene. Für eine Liste von Bitmatrizen wird durch Rechnung
geprüft, dass jede Matrix die Koordinate `i` erhält. Die Anzahlen der
Fixvektoren mit `x i ≠ 0` summieren sich dann zu einer Listensumme. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Prüft, ob die Zeile `i` einer Bitmatrix die Zeile der Einheitsmatrix ist. -/
def rowCheck (d i : ℕ) (cs : List ℕ) : Bool :=
  (List.range d).all fun j => (cs[j]!).testBit i == decide (i = j)

/-! ### Die Zeilenprüfung -/

/-- Bei bestandener Prüfung stimmt die Koordinate `i` jeder Spalte mit der
des zugehörigen Einheitsvektors überein. -/
theorem rowCheck_entry {d : ℕ} {cs : List ℕ} {i : Fin d}
    (h : rowCheck d i.val cs = true) (j : Fin d) :
    (unpack d (cs[j.val]!)) i = (unit j : Vec d) i := by
  unfold rowCheck at h
  have h1 : ((cs[j.val]!).testBit i.val == decide (i.val = j.val)) = true :=
    List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  have h2 : (cs[j.val]!).testBit i.val = decide (i.val = j.val) := eq_of_beq h1
  have h3 : (unpack d (cs[j.val]!)) i =
      if (cs[j.val]!).testBit i.val then (1 : F) else 0 := by
    rfl
  rw [h3, h2]
  by_cases hij : i = j
  · subst hij
    rw [sliceUnit_same]
    simp
  · have hv : ¬ i.val = j.val := fun e => hij (Fin.ext e)
    rw [sliceUnit_other hij]
    simp [hv]

/-- Eine Bitmatrix mit bestandener Zeilenprüfung erhält die Koordinate `i`. -/
theorem rowCheck_spec {d : ℕ} {cs : List ℕ} {i : Fin d}
    (h : rowCheck d i.val cs = true) (x : Vec d) : bitMap d cs x i = x i := by
  -- Zerlegung in Einheitsvektoren und Vergleich der einzelnen Summanden.
  have hs : (bitMap d cs (∑ j : Fin d, x j • (unit j : Vec d))) i =
      (∑ j : Fin d, x j • (unit j : Vec d)) i := by
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, bitMap_unit]
    change x j • (unpack d (cs[j.val]!)) i = x j • (unit j : Vec d) i
    rw [rowCheck_entry h j]
  rw [vec_units x] at hs
  exact hs

/-! ### Tabellen von Bitmatrizen -/

/-- Eine für alle Matrizen einer Liste bestandene Prüfung gilt für jeden Eintrag. -/
theorem table_entry {p : List ℕ → Bool} {ms : List (List ℕ)}
    (hp : ms.all p = true) {k : ℕ} (hk : k < ms.length) :
    p ms[k]! = true := by
  have he : ms[k]! = ms[k] := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [he]
  exact List.all_eq_true.mp hp _ (List.getElem_mem hk)

/-- Eine geprüfte Familie von Bitmatrizen erhält die Koordinate `i`, und die
Anzahlen ihrer Fixvektoren mit `x i ≠ 0` ergeben eine berechenbare Listensumme. -/
theorem slice_table {d n : ℕ} {ms : List (List ℕ)} (i : Fin d) (hl : ms.length = n)
    (hv : ms.all (matrixValid d) = true) (ht : ms.all (rowCheck d i.val) = true) :
    (∀ j (x : Vec d), family d n ms j x i = x i) ∧
    ∑ j : Fin n, Nat.card {x : Slice i // family d n ms j x.val = x.val} =
      (ms.map (sliceTerm d i.val)).sum := by
  subst hl
  have hr : ∀ (j : Fin ms.length) (x : Vec d), bitMap d ms[j.val]! x i = x i := by
    intro j x
    have hj : rowCheck d i.val ms[j.val]! = true := table_entry ht j.isLt
    exact rowCheck_spec hj x
  constructor
  · intro j x
    exact hr j x
  · rw [← sum_matrix_entries (sliceTerm d i.val) ms]
    apply Finset.sum_congr rfl
    intro j _
    exact slice_rank i (matrixValid_entry hv j.isLt) (hr j)

end Gruppen2048.PC.Plane
