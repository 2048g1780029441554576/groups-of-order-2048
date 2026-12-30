module

public import Gruppen2048.CubicDualCheck

/-!
# Prüfung der Vertauschbarkeit und der Bewegung von Linienkennzahlen

Zwei Basiswechsel P und Q sind durch die Bitlisten `xs` und `ys` ihrer
Spalten gegeben. Die Prüfung `commuteCheck d xs ys` vergleicht die Spalten
der beiden Produkte und liefert damit P * Q = Q * P.

Der zweite Teil überträgt Gleichungen zwischen Kennzahlen von Linearformen
auf die Linearformen selbst. So wird die Wirkung von Q auf die Schlüssel
der Tensoren mit eindimensionalem Träger allein an Bitvektoren abgelesen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

/-- Vergleicht die Spalten der beiden Produkte zweier kodierter Matrizen. -/
def commuteCheck (d : ℕ) (xs ys : List ℕ) : Bool :=
  (List.range d).all fun i => applyBits xs ys[i]! == applyBits ys xs[i]!

variable {d : ℕ} {P Q : First d}

/-- Zwei Basiswechsel vertauschen, wenn sie auf den Einheitsvektoren
vertauschen. -/
theorem mul_comm_of_units
    (h : ∀ i : Fin d, P (Q (unit i)) = Q (P (unit i))) :
    P * Q = Q * P := by
  have hs : ∀ x : Vec d, P (Q x) = Q (P x) := by
    intro x
    -- Zerlegung von x in Einheitsvektoren, danach Linearität.
    rw [← vec_units x]
    simp only [map_sum, map_smul, h]
  apply LinearEquiv.ext
  intro x
  change P (Q x) = Q (P x)
  exact hs x

/-- Die bestandene Prüfung liefert die Gleichheit der einzelnen Spalten. -/
theorem commuteCheck_column {xs ys : List ℕ}
    (h : commuteCheck d xs ys = true) (i : Fin d) :
    applyBits xs (ys[i.val]!) = applyBits ys (xs[i.val]!) := by
  unfold commuteCheck at h
  have hb : (applyBits xs (ys[i.val]!) == applyBits ys (xs[i.val]!)) = true :=
    List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  exact eq_of_beq hb

/-- Eine bestandene Prüfung liefert die Vertauschbarkeit der Basiswechsel. -/
theorem commuteCheck_ok {xs ys : List ℕ} (hP : Encodes P xs)
    (hQ : Encodes Q ys) (h : commuteCheck d xs ys = true) :
    P * Q = Q * P := by
  apply mul_comm_of_units
  intro i
  calc
    P (Q (unit i)) = P (unpack d (ys[i.val]!)) :=
      congrArg (fun v : Vec d => P v) (hQ.2.2 i)
    _ = unpack d (applyBits xs (ys[i.val]!)) :=
      (Encodes.apply hP (ys[i.val]!)).symm
    _ = unpack d (applyBits ys (xs[i.val]!)) :=
      congrArg (fun n : ℕ => unpack d n) (commuteCheck_column h i)
    _ = Q (unpack d (xs[i.val]!)) := Encodes.apply hQ (xs[i.val]!)
    _ = Q (P (unit i)) :=
      congrArg (fun v : Vec d => Q v) (hP.2.2 i).symm

/-- Eine Gleichung der Kennzahlen bestimmt den Rückzug einer Linearform. -/
theorem pullForm_of_code {gs : List ℕ} (hQ : DualColumns Q gs)
    {l m : Covec d} (h : applyBits gs (covecCode l) = covecCode m) :
    pullForm Q l = m :=
  covecCode_inj ((DualColumns.apply hQ l).symm.trans h)

/-- Das XOR zweier Kennzahlen als Bild bedeutet die Summe der Formen. -/
theorem pullForm_of_code_xor {gs : List ℕ} (hQ : DualColumns Q gs)
    {l m n : Covec d}
    (h : applyBits gs (covecCode l) = covecCode m ^^^ covecCode n) :
    pullForm Q l = m + n :=
  pullForm_of_code hQ (h.trans (covec_add m n).symm)

/-- Die Bewegung eines Linienschlüssels wird an den Kennzahlen abgelesen.
Die zweite Form ist dabei nur bis auf Addition der ersten bestimmt. -/
theorem moveCodes_ok {gs : List ℕ} (hQ : DualColumns Q gs) (a b : LineKey P)
    (hl : applyBits gs (covecCode a.l) = covecCode b.l)
    (hb : applyBits gs (covecCode a.b) = covecCode b.b ∨
      applyBits gs (covecCode a.b) = covecCode b.b ^^^ covecCode b.l) :
    pullForm Q a.l = b.l ∧
      (pullForm Q a.b = b.b ∨ pullForm Q a.b = b.b+b.l) := by
  refine ⟨pullForm_of_code hQ hl, ?_⟩
  rcases hb with h | h
  · exact Or.inl (pullForm_of_code hQ h)
  · exact Or.inr (pullForm_of_code_xor hQ h)

end Gruppen2048.Binary.Third.Pairing
