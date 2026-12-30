module

public import Gruppen2048.CubicLineBits
public import Mathlib.Tactic.Ring

/-!
# Numerische Produkte von Linearformen

Die Bitmuster `productWord` und `lineWord` stimmen mit den Koeffizienten
von `productCol` und `lineForm` überein. Auf der Diagonalen ist der
Koeffizient das Produkt der beiden Werte, außerhalb der Diagonalen ist er
der Wert der Polarform, also die Summe der beiden gemischten Produkte.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d m : ℕ}

/-- Das Bit des numerischen Produkts an einem einzelnen Platz. -/
def productBit (a b : ℕ) (p : ℕ × ℕ) : Bool :=
  if p.1 = p.2 then a.testBit p.1 && b.testBit p.1
    else (a.testBit p.1 && b.testBit p.2) ^^ (a.testBit p.2 && b.testBit p.1)

/-- Auf der Diagonalen steht die Konjunktion der beiden Bits. -/
theorem productBit_diag (a b i j : ℕ) (h : i = j) :
    productBit a b (i, j) = (a.testBit i && b.testBit i) :=
  ite_eq_left h

/-- Außerhalb der Diagonalen steht das XOR der gemischten Konjunktionen. -/
theorem productBit_off (a b i j : ℕ) (h : ¬ i = j) :
    productBit a b (i, j) =
      ((a.testBit i && b.testBit j) ^^ (a.testBit j && b.testBit i)) :=
  ite_eq_right h

/-- Die Bits des Produktworts werden an den Plätzen abgelesen. -/
theorem productWord_bit {ps : Places} (h : GoodPlaces d m ps) (a b : ℕ)
    (p : Fin m) :
    (productWord ps a b).testBit p.val =
      productBit a b
        ((placesEquiv h p).val.1.val, (placesEquiv h p).val.2.val) := by
  have hi : p.val < ps.length := by
    rw [h.1]
    exact p.isLt
  change (pack (productBit a b) ps).testBit p.val = _
  exact (pack_bit (productBit a b) hi).trans
    (congrArg (productBit a b) (places_get h p))

/-- Die Konjunktion zweier Vergleichsbits ist das Produkt der Skalare. -/
theorem scalar_and_bit (x y : F) :
    (if (decide (x = 1) && decide (y = 1)) = true then (1 : F) else 0) =
      x * y := by
  rcases scalar_cases x with rfl | rfl <;>
    rcases scalar_cases y with rfl | rfl <;>
      decide

/-- Das XOR zweier Konjunktionen ist die Summe der beiden Produkte. -/
theorem scalar_xor_bit (x y z w : F) :
    (if ((decide (x = 1) && decide (y = 1)) ^^
        (decide (z = 1) && decide (w = 1))) = true then (1 : F) else 0) =
      x * y + z * w := by
  rcases scalar_cases x with rfl | rfl <;>
    rcases scalar_cases y with rfl | rfl <;>
      rcases scalar_cases z with rfl | rfl <;>
        rcases scalar_cases w with rfl | rfl <;>
          decide

/-- Die Polarform eines Produkts ist die Summe der gemischten Produkte. -/
theorem pol_product (a b : Covec d) (u v : Vec d) :
    toField (pol (fun x : Vec d => fromField (a x * b x)) u v) =
      a u * b v + a v * b u := by
  have hs (x y z : Vec 1) :
      toField (x - y - z) = toField x - toField y - toField z := by
    rw [map_sub, map_sub]
  have ha : a (u + v) = a u + a v := map_add a u v
  have hb : b (u + v) = b u + b v := map_add b u v
  change toField (fromField (a (u + v) * b (u + v)) -
    fromField (a u * b u) - fromField (a v * b v)) = _
  rw [hs, toField_from, toField_from, toField_from, ha, hb]
  ring

/-- Die Koeffizienten eines Produkts von Linearformen, ausgedrückt durch
die Werte auf den Einheitsvektoren. -/
theorem productCol_coeff (a b : Covec d) (q : Pair d) :
    toField (productCol a b q) =
      if q.val.1 = q.val.2 then a (unit q.val.1) * b (unit q.val.1)
      else a (unit q.val.1) * b (unit q.val.2) +
        a (unit q.val.2) * b (unit q.val.1) := by
  change toField (if q.val.1 = q.val.2
      then fromField (a (unit q.val.1) * b (unit q.val.1))
      else pol (fun x : Vec d => fromField (a x * b x))
        (unit q.val.1) (unit q.val.2)) = _
  by_cases hq : q.val.1 = q.val.2
  · rw [ite_eq_left hq, ite_eq_left hq, toField_from]
  · rw [ite_eq_right hq, ite_eq_right hq]
    exact pol_product a b (unit q.val.1) (unit q.val.2)

/-- Das numerische Produktbit zweier Kennzahlen ist als Skalar der
Koeffizient des Produkts der Linearformen. -/
theorem productBit_covec (a b : Covec d) (q : Pair d) :
    (if productBit (covecCode a) (covecCode b)
        (q.val.1.val, q.val.2.val) = true then (1 : F) else 0) =
      if q.val.1 = q.val.2 then a (unit q.val.1) * b (unit q.val.1)
      else a (unit q.val.1) * b (unit q.val.2) +
        a (unit q.val.2) * b (unit q.val.1) := by
  by_cases hq : q.val.1 = q.val.2
  · have hv : q.val.1.val = q.val.2.val := congrArg Fin.val hq
    rw [productBit_diag _ _ _ _ hv, covecCode_bit a q.val.1,
      covecCode_bit b q.val.1, ite_eq_left hq]
    exact scalar_and_bit _ _
  · have hv : ¬ q.val.1.val = q.val.2.val := fun he => hq (Fin.ext he)
    rw [productBit_off _ _ _ _ hv, covecCode_bit a q.val.1,
      covecCode_bit b q.val.2, covecCode_bit a q.val.2,
      covecCode_bit b q.val.1, ite_eq_right hq]
    exact scalar_xor_bit _ _ _ _

/-- Das Produktwort zweier Kennzahlen kodiert die Koeffizientenspalte des
Produkts der Linearformen. -/
theorem productWord_eq {ps : Places} (h : GoodPlaces d m ps) (a b : Covec d) :
    unpack m (productWord ps (covecCode a) (covecCode b)) =
      coeffCodec h (productCol a b) := by
  funext p
  change (if (productWord ps (covecCode a) (covecCode b)).testBit p.val = true
    then (1 : F) else 0) = _
  rw [productWord_bit h, coeffCodec_apply, productCol_coeff]
  exact productBit_covec a b (placesEquiv h p)

/-- Das Zeilenwort zweier Kennzahlen kodiert die Koeffizienten der
zugehörigen Form mit eindimensionalem Träger. -/
theorem lineWord_eq {ps : Places} (h : GoodPlaces d m ps) (a b : Covec d) :
    unpack m (lineWord ps (covecCode a) (covecCode b)) =
      coeffCodec h (lineForm a b) := by
  have hw : unpack m (lineWord ps (covecCode a) (covecCode b)) =
      unpack m (productWord ps (covecCode b) (covecCode b)) +
        unpack m (productWord ps (covecCode a) (covecCode b)) :=
    unpack_xor m _ _
  rw [hw, productWord_eq h b b, productWord_eq h a b]
  exact (map_add (coeffCodec h) (productCol b b) (productCol a b)).symm

end Gruppen2048.Binary.Third.Pairing
