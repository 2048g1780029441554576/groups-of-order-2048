module

public import Gruppen2048.PcGraphCols

/-!
# Verträglichkeit der Graphauswertung mit linearen Abbildungen

Die Auswertung `evalG x v` ist in beiden Argumenten additiv. Eine Gleichung der
Form `U (evalG x v) = evalG (T x) (B v)` muss deshalb nur für Einheitsvektoren
geprüft werden. Am Ende steht die Fassung für Bitmatrizen, deren Voraussetzung
eine endliche Prüfung auf den Spalten ist.

Vorausgesetzt wird, dass `vec_units`, `bitMap` und `bitMap_unit` über
`PcGraphCols` transitiv sichtbar sind.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Gruppen2048.PC.Plane

/-- Der Körper mit zwei Elementen enthält nur null und eins. -/
theorem graphComp_scalar : ∀ a : F, a = 0 ∨ a = 1 := by decide

/-- Zwei additive Abbildungen, die den Nullvektor erhalten und auf allen
Einheitsvektoren übereinstimmen, sind über dem Zweierkörper gleich. -/
theorem additive_ext_units {d m : ℕ} {f g : Vec d → Vec m}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfa : ∀ x y : Vec d, f (x + y) = f x + f y)
    (hga : ∀ x y : Vec d, g (x + y) = g x + g y)
    (h : ∀ i : Fin d, f (unit i) = g (unit i)) (x : Vec d) : f x = g x := by
  -- Übereinstimmung auf jedem einzelnen Summanden der Basisdarstellung.
  have hterm : ∀ i : Fin d,
      f (x i • (unit i : Vec d)) = g (x i • (unit i : Vec d)) := by
    intro i
    rcases graphComp_scalar (x i) with ha | ha
    · rw [ha, zero_smul, hf0, hg0]
    · rw [ha, one_smul]
      exact h i
  -- Übereinstimmung auf allen endlichen Teilsummen.
  have key : ∀ s : Finset (Fin d),
      f (∑ i ∈ s, x i • (unit i : Vec d)) = g (∑ i ∈ s, x i • (unit i : Vec d)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sum_empty, hf0, hg0]
    · intro i t hi ih
      rw [Finset.sum_insert hi, hfa, hga, hterm i, ih]
  exact (congrArg f (vec_units x)).symm.trans
    ((key Finset.univ).trans (congrArg g (vec_units x)))

/-- Gilt die Vertauschungsgleichung für alle Spalten der Einheitsparameter, so
gilt sie für alle Parameter und alle Vektoren. -/
theorem intertwines {U : Vec 8 →ₗ[F] Vec 8} {T : Vec 16 →ₗ[F] Vec 16}
    {B : Vec 5 →ₗ[F] Vec 5} (h : ∀ (i : Fin 16) (j : Fin 5),
      U (col (unit i) j) = evalG (T (unit i)) (B (unit j))) (x : Vec 16) (v : Vec 5) :
    U (evalG x v) = evalG (T x) (B v) := by
  -- Erster Schritt: fester Einheitsparameter, beliebiger Vektor.
  have hv : ∀ i : Fin 16,
      U (evalG (unit i) v) = evalG (T (unit i)) (B v) := by
    intro i
    refine additive_ext_units
      (f := fun w : Vec 5 => U (evalG (unit i) w))
      (g := fun w : Vec 5 => evalG (T (unit i)) (B w)) ?_ ?_ ?_ ?_ ?_ v
    · change U (evalG (unit i) 0) = 0
      rw [evalG_zero, map_zero U]
    · change evalG (T (unit i)) (B 0) = 0
      rw [map_zero B, evalG_zero]
    · intro a b
      change U (evalG (unit i) (a + b)) = U (evalG (unit i) a) + U (evalG (unit i) b)
      rw [evalG_add, map_add U]
    · intro a b
      change evalG (T (unit i)) (B (a + b)) =
        evalG (T (unit i)) (B a) + evalG (T (unit i)) (B b)
      rw [map_add B a b, evalG_add]
    · intro j
      change U (evalG (unit i) (unit j)) = evalG (T (unit i)) (B (unit j))
      rw [evalG_unit (unit i) j]
      exact h i j
  -- Zweiter Schritt: beliebiger Parameter bei festem Vektor.
  refine additive_ext_units
    (f := fun y : Vec 16 => U (evalG y v))
    (g := fun y : Vec 16 => evalG (T y) (B v)) ?_ ?_ ?_ ?_ ?_ x
  · change U (evalG 0 v) = 0
    rw [evalG_zero_left, map_zero U]
  · change evalG (T 0) (B v) = 0
    rw [map_zero T, evalG_zero_left]
  · intro a b
    change U (evalG (a + b) v) = U (evalG a v) + U (evalG b v)
    rw [evalG_add_left, map_add U]
  · intro a b
    change evalG (T (a + b)) (B v) = evalG (T a) (B v) + evalG (T b) (B v)
    rw [map_add T a b, evalG_add_left]
  · intro i
    exact hv i

/-- Fassung für Bitmatrizen: Die Voraussetzung betrifft nur die endlich vielen
Spalten der drei Matrizen. -/
theorem intertwines_matrices {u t b : List ℕ}
    (h : ∀ (i : Fin 16) (j : Fin 5),
      bitMap 8 u (col (unit i) j) =
        evalG (unpack 16 (t[i.val]!)) (unpack 5 (b[j.val]!)))
    (x : Vec 16) (v : Vec 5) :
    bitMap 8 u (evalG x v) = evalG (bitMap 16 t x) (bitMap 5 b v) := by
  -- Die Bilder der Einheitsvektoren sind genau die entpackten Spalten.
  have hu : ∀ (i : Fin 16) (j : Fin 5),
      bitMap 8 u (col (unit i) j) =
        evalG (bitMap 16 t (unit i)) (bitMap 5 b (unit j)) := by
    intro i j
    rw [bitMap_unit (d := 16) (cols := t) i, bitMap_unit (d := 5) (cols := b) j]
    exact h i j
  exact intertwines (U := bitMap 8 u) (T := bitMap 16 t) (B := bitMap 5 b) hu x v

end Gruppen2048.PC.Graph
