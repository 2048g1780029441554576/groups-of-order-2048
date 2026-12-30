module

public import Gruppen2048.PcGraphBasic

/-! Spalten und Auswertung der homogenisierten Graphen. Ein Parameter ist durch
seine fünf Spalten eindeutig bestimmt, und jede Familie von fünf Vektoren mit
den Einheitsvektoren als hohem Teil stammt von einem Parameter. -/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Gruppen2048.PC.Plane

/-! ### Skalare und Einheitsvektoren -/

/-- Im Zweierkörper ist jedes von null verschiedene Element gleich eins. -/
theorem scalar_eq_one : ∀ a : F, a ≠ 0 → a = 1 := by decide

/-- Im Zweierkörper ist eins nicht null. -/
theorem scalar_one_ne : (1 : F) ≠ 0 := by decide

/-- Koordinaten eines Einheitsvektors. -/
theorem unit_apply_ite {d : ℕ} (i j : Fin d) :
    (unit i : Vec d) j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    simp [unit]
  · simp [unit, h, Ne.symm h]

/-- Die homogenisierende Koordinate eines Parameters ist eins. -/
theorem param_last (x : Param) : x.val 15 = 1 :=
  scalar_eq_one _ x.property

/-! ### Koordinaten der Spalten -/

/-- Niedrige Koordinaten einer Spalte. -/
theorem col_low (x : Vec 16) (j : Fin 5) (i : Fin 8) (hi : i.val < 3) :
    col x j i = x ⟨j.val * 3 + i.val, by omega⟩ := by
  simp only [col]
  rw [dite_eq_left hi]

/-- Hohe Koordinaten einer Spalte. -/
theorem col_high (x : Vec 16) (j : Fin 5) (i : Fin 8) (hi : ¬ i.val < 3) :
    col x j i = if i.val = 3 + j.val then x 15 else 0 := by
  simp only [col]
  rw [dite_eq_right hi]

/-- Der hohe Teil einer Spalte ist ein Vielfaches des Einheitsvektors. -/
theorem col_at_high (x : Vec 16) (j k : Fin 5) :
    col x j ⟨3 + k.val, by omega⟩ = if k = j then x 15 else 0 := by
  have h : ¬ (⟨3 + k.val, by omega⟩ : Fin 8).val < 3 :=
    Nat.not_lt.mpr (Nat.le_add_right 3 k.val)
  rw [col_high x j _ h]
  by_cases hk : k = j
  · subst hk
    simp
  · have hv : ¬ (3 + k.val = 3 + j.val) := fun e => hk (Fin.ext (by omega))
    rw [ite_eq_right hk]
    exact ite_eq_right hv

/-- Jede Koordinate unterhalb von 15 tritt in genau der Spalte `i / 3` auf. -/
theorem col_div_mod (x : Vec 16) (i : Fin 16) (hi : i.val < 15) :
    col x ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ = x i := by
  have hm : (⟨i.val % 3, by omega⟩ : Fin 8).val < 3 := by
    change i.val % 3 < 3
    omega
  rw [col_low x _ _ hm]
  exact congrArg x (Fin.ext (by
    change i.val / 3 * 3 + i.val % 3 = i.val
    omega))

/-- Die Spalten hängen additiv vom Parametervektor ab. -/
theorem col_add (x y : Vec 16) (j : Fin 5) : col (x+y) j = col x j + col y j := by
  funext i
  rw [Pi.add_apply]
  by_cases hi : i.val < 3
  · rw [col_low _ _ _ hi, col_low x _ _ hi, col_low y _ _ hi, Pi.add_apply]
  · rw [col_high _ _ _ hi, col_high x _ _ hi, col_high y _ _ hi]
    by_cases hij : i.val = 3 + j.val
    · simp only [ite_eq_left hij, Pi.add_apply]
    · simp only [ite_eq_right hij, add_zero]

/-- Der Nullvektor hat verschwindende Spalten. -/
theorem col_zero (j : Fin 5) : col 0 j = 0 := by
  funext i
  by_cases hi : i.val < 3
  · rw [col_low _ _ _ hi]
    simp
  · rw [col_high _ _ _ hi]
    simp

/-! ### Auswertung -/

/-- Koordinatenweise Form der Auswertung. -/
theorem evalG_apply (x : Vec 16) (v : Vec 5) (i : Fin 8) :
    evalG x v i = ∑ j : Fin 5, v j * col x j i := by
  simp only [evalG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Die Auswertung am Einheitsvektor liefert die zugehörige Spalte. -/
theorem evalG_unit (x : Vec 16) (j : Fin 5) : evalG x (unit j) = col x j := by
  simp [evalG, unit_apply_ite]

/-- Die Auswertung am Nullvektor verschwindet. -/
theorem evalG_zero (x : Vec 16) : evalG x 0 = 0 := by
  simp [evalG]

/-- Die Auswertung ist additiv im Argument. -/
theorem evalG_add (x : Vec 16) (v w : Vec 5) : evalG x (v+w) = evalG x v + evalG x w := by
  simp only [evalG, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Die Auswertung ist additiv im Parametervektor. -/
theorem evalG_add_left (x y : Vec 16) (v : Vec 5) :
    evalG (x+y) v = evalG x v + evalG y v := by
  simp only [evalG, col_add, smul_add, Finset.sum_add_distrib]

/-- Der verschwindende Parametervektor liefert die Nullabbildung. -/
theorem evalG_zero_left (v : Vec 5) : evalG 0 v = 0 := by
  simp [evalG, col_zero]

/-- Der hohe Teil eines Graphenpunktes ist das Argument selbst. -/
theorem high_eval (x : Param) (v : Vec 5) : high (evalG x.val v) = v := by
  funext k
  change evalG x.val v ⟨3 + k.val, by omega⟩ = v k
  rw [evalG_apply]
  simp only [col_at_high, param_last]
  simp

/-- Der hohe Teil der Spalte `j` ist der Einheitsvektor `j`. -/
theorem high_col (x : Param) (j : Fin 5) : high (col x.val j) = unit j := by
  rw [← evalG_unit, high_eval]

/-! ### Parameter und Spaltenfamilien -/

/-- Ein Parameter ist durch seine Spalten eindeutig bestimmt. -/
theorem param_ext {x y : Param} (h : ∀ j : Fin 5, col x.val j = col y.val j) : x = y := by
  apply Subtype.ext
  funext i
  by_cases hi : i.val < 15
  · have e := congrFun (h ⟨i.val / 3, by omega⟩) ⟨i.val % 3, by omega⟩
    exact (col_div_mod x.val i hi).symm.trans (e.trans (col_div_mod y.val i hi))
  · have hl : i = 15 := Fin.ext (by
      change i.val = 15
      omega)
    rw [hl, param_last x, param_last y]

/-- Setzt die niedrigen Teile von fünf Vektoren zu einem Parametervektor zusammen.
Die letzte Koordinate wird auf eins gesetzt. -/
def glueCols (w : Fin 5 → Vec 8) : Vec 16 :=
  fun i => if hi : i.val < 15 then w ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ else 1

/-- Koordinaten des zusammengesetzten Vektors unterhalb von 15. -/
theorem glueCols_low (w : Fin 5 → Vec 8) (i : Fin 16) (hi : i.val < 15) :
    glueCols w i = w ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ := by
  simp only [glueCols]
  rw [dite_eq_left hi]

/-- Oberhalb der niedrigen Koordinaten steht eine Eins. -/
theorem glueCols_high (w : Fin 5 → Vec 8) (i : Fin 16) (hi : ¬ i.val < 15) :
    glueCols w i = 1 := by
  simp only [glueCols]
  rw [dite_eq_right hi]

/-- Die letzte Koordinate des zusammengesetzten Vektors ist eins. -/
theorem glueCols_last (w : Fin 5 → Vec 8) : glueCols w 15 = 1 :=
  glueCols_high w 15 (by decide)

/-- Jede Familie mit den Einheitsvektoren als hohem Teil ist eine Spaltenfamilie. -/
theorem col_exists (w : Fin 5 → Vec 8) (h : ∀ j, high (w j) = unit j) :
    ∃ x : Param, ∀ j, col x.val j = w j := by
  refine ⟨⟨glueCols w, fun h0 => scalar_one_ne ((glueCols_last w).symm.trans h0)⟩,
    fun j => ?_⟩
  funext i
  change col (glueCols w) j i = w j i
  by_cases hi : i.val < 3
  · -- Niedrige Koordinaten: Division mit Rest liefert Spalte und Zeile zurück.
    have hlt : (⟨j.val * 3 + i.val, by omega⟩ : Fin 16).val < 15 := by
      change j.val * 3 + i.val < 15
      omega
    rw [col_low _ _ _ hi, glueCols_low w _ hlt]
    have ha : (⟨(j.val * 3 + i.val) / 3, by omega⟩ : Fin 5) = j := Fin.ext (by
      change (j.val * 3 + i.val) / 3 = j.val
      omega)
    have hb : (⟨(j.val * 3 + i.val) % 3, by omega⟩ : Fin 8) = i := Fin.ext (by
      change (j.val * 3 + i.val) % 3 = i.val
      omega)
    change w ⟨(j.val * 3 + i.val) / 3, by omega⟩ ⟨(j.val * 3 + i.val) % 3, by omega⟩ = w j i
    rw [ha, hb]
  · -- Hohe Koordinaten: Hier greift die Voraussetzung an den hohen Teil.
    have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 8) = i := Fin.ext (by
      change 3 + (i.val - 3) = i.val
      omega)
    have hh := congrFun (h j) ⟨i.val - 3, by omega⟩
    have hw : w j i = (unit j : Vec 5) ⟨i.val - 3, by omega⟩ :=
      (congrArg (w j) hidx).symm.trans hh
    rw [col_high _ _ _ hi, glueCols_last, hw, unit_apply_ite]
    by_cases hij : i.val = 3 + j.val
    · have hk : (⟨i.val - 3, by omega⟩ : Fin 5) = j := Fin.ext (by
        change i.val - 3 = j.val
        omega)
      rw [ite_eq_left hij, ite_eq_left hk]
    · have hk : ¬ (⟨i.val - 3, by omega⟩ : Fin 5) = j := fun e => hij (by
        have e' : i.val - 3 = j.val := congrArg Fin.val e
        omega)
      rw [ite_eq_right hij, ite_eq_right hk]

end Gruppen2048.PC.Graph
