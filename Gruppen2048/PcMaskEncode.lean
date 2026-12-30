module

public import Gruppen2048.Monomials

/-!
# Kodierung binärer Vektoren durch Bitmasken

Ein Vektor über dem Zweierkörper wird durch `coords` als natürliche Zahl
gepackt. Die Abbildung `encode` wendet darauf eine Liste von Spalten in
Bitdarstellung an. Alle Gleichungen zwischen Bitmasken werden durch Vergleich
der entpackten Vektoren in jeder Dimension bewiesen. Deshalb werden keine
oberen Schranken für die Spalten benötigt.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Die Koordinaten eines binären Vektors als Bitmaske. -/
def coords {d : ℕ} (x : Vec d) : ℕ :=
  Binary.pack (fun i : ℕ => if hi : i < d then decide (x ⟨i,hi⟩ ≠ 0) else false) (List.range d)

/-- Das Bild eines Vektors unter den Spalten `bs`, wieder als Bitmaske. -/
def encode {d : ℕ} (bs : List ℕ) (x : Vec d) := applyBits bs (coords x)

/-- Zwei Zahlen sind gleich, wenn sie in jeder Dimension denselben Vektor liefern. -/
theorem eq_of_unpack {a b : ℕ} (h : ∀ m : ℕ, unpack m a = unpack m b) : a = b := by
  have key : ∀ p q : Bool,
      (if p = true then (1 : F) else 0) = (if q = true then (1 : F) else 0) → p = q := by
    intro p q
    cases p <;> cases q <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  -- Bit i wird bereits in Dimension i+1 sichtbar.
  have hi := congrFun (h (i + 1)) ⟨i, Nat.lt_add_one i⟩
  exact key _ _ hi

/-- Bit i der Maske gibt an, ob die Koordinate i von null verschieden ist. -/
theorem coords_testBit {d : ℕ} (x : Vec d) (i : Fin d) :
    (coords x).testBit i.val = decide (x i ≠ 0) := by
  have hi : i.val < (List.range d).length := by
    rw [List.length_range]
    exact i.isLt
  have hr : (List.range d)[i.val]! = i.val := by
    simp
  have h := Binary.pack_bit
    (fun j : ℕ => if hj : j < d then decide (x ⟨j,hj⟩ ≠ 0) else false) hi
  rw [hr] at h
  exact h.trans (dite_eq_left i.isLt)

/-- Das Entpacken macht das Packen der Koordinaten rückgängig. -/
theorem unpack_coords {d : ℕ} (x : Vec d) : unpack d (coords x) = x := by
  have key : ∀ a : F, (if decide (a ≠ 0) = true then (1 : F) else 0) = a := by
    decide
  funext i
  change (if (coords x).testBit i.val = true then (1 : F) else 0) = x i
  rw [coords_testBit]
  exact key (x i)

/-- Die Kodierung ist die Linearkombination der entpackten Spalten. -/
theorem unpack_encode {d m : ℕ} {bs : List ℕ} (hl : bs.length = d) (x : Vec d) :
    unpack m (encode bs x) = ∑ i : Fin d, x i • unpack m (bs[i.val]!) := by
  have h := unpack_applyBits (d := m) hl (coords x)
  rw [unpack_coords] at h
  exact h

/-- Auf entpackten Zahlen stimmt die Kodierung mit `applyBits` überein. -/
theorem encode_apply {d : ℕ} {bs : List ℕ} (hl : bs.length = d) (v : ℕ) :
    encode bs (unpack d v) = applyBits bs v := by
  apply eq_of_unpack
  intro m
  exact (unpack_encode hl (unpack d v)).trans (unpack_applyBits (d := m) hl v).symm

/-- Die Addition von Vektoren wird zum bitweisen XOR der Masken. -/
theorem encode_add {d : ℕ} {bs : List ℕ} (hl : bs.length = d) (x y : Vec d) :
    encode bs (x+y) = encode bs x ^^^ encode bs y := by
  apply eq_of_unpack
  intro m
  rw [unpack_xor, unpack_encode hl (x + y), unpack_encode hl x, unpack_encode hl y]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Der Nullvektor hat die leere Maske als Bild. -/
theorem encode_zero {d : ℕ} (bs : List ℕ) (hl : bs.length = d) :
    encode bs (0 : Vec d) = 0 := by
  apply eq_of_unpack
  intro m
  rw [unpack_encode hl (0 : Vec d), unpack_zero]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Ein Einheitsvektor wählt aus einer Linearkombination genau einen Summanden aus. -/
theorem sum_unit_smul {d m : ℕ} (i : Fin d) (f : Fin d → Vec m) :
    ∑ j : Fin d, (unit i : Vec d) j • f j = f i := by
  simp [unit]

/-- Das Bild des Einheitsvektors i ist die Spalte i. -/
theorem encode_unit {d : ℕ} {bs : List ℕ} (hl : bs.length = d) (i : Fin d) :
    encode bs (unit i) = bs[i.val]! := by
  apply eq_of_unpack
  intro m
  exact (unpack_encode hl (unit i)).trans
    (sum_unit_smul i (fun j : Fin d => unpack m (bs[j.val]!)))

end Gruppen2048.PC.Plane
