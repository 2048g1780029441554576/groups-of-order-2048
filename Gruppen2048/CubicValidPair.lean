module

public import Gruppen2048.CubicLineBits

/-!
# Gültige Paare von Kennzahlen

Der boolesche Test `validPair` auf zwei Kennzahlen entspricht genau den
Bedingungen an einen Schlüssel aus zwei Linearformen. Die Schlüssel zu
einem Basiswechsel werden dadurch injektiv auf Paare von Zahlen unterhalb
von 2^d abgebildet, und das Bild besteht genau aus den gültigen Paaren.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d : ℕ}

/-- Der boolesche Test als Aussage über natürliche Zahlen. -/
theorem validPair_nat_iff (gs : List ℕ) (l b : ℕ) :
    validPair gs l b = true ↔
      b ≠ 0 ∧ b ≠ l ∧ b ≤ b ^^^ l ∧ applyBits gs l = l ∧
        (applyBits gs b = b ∨ applyBits gs b = b ^^^ l) := by
  simp only [validPair, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- Gleiche Kennzahlen gehören zu gleichen Linearformen. -/
theorem validPair_code_eq (l b : Covec d) :
    covecCode l = covecCode b ↔ l = b :=
  ⟨fun h => covecCode_inj h, fun h => congrArg (covecCode (d := d)) h⟩

/-- Nur die Nullform hat die Kennzahl null. -/
theorem validPair_code_zero (b : Covec d) : covecCode b = 0 ↔ b = 0 :=
  ⟨fun h => covecCode_inj (h.trans (covec_zero d).symm),
    fun h => (congrArg (covecCode (d := d)) h).trans (covec_zero d)⟩

/-- Der Test auf den Kennzahlen prüft genau die Bedingungen an die
beiden Linearformen. -/
theorem validPair_iff {P : First d} {gs : List ℕ}
    (hm : ∀ l : Covec d, applyBits gs (covecCode l) = covecCode (pullForm P l))
    (l b : Covec d) :
    validPair gs (covecCode l) (covecCode b) = true ↔
      b ≠ 0 ∧ b ≠ l ∧ covecCode b ≤ covecCode (b+l) ∧ pullForm P l = l ∧
        (pullForm P b = b ∨ pullForm P b = b+l) := by
  rw [validPair_nat_iff, hm l, hm b, ← covec_add b l]
  exact and_congr (not_congr (validPair_code_zero b))
    (and_congr (not_congr (validPair_code_eq b l))
      (and_congr Iff.rfl
        (and_congr (validPair_code_eq (pullForm P l) l)
          (or_congr (validPair_code_eq (pullForm P b) b)
            (validPair_code_eq (pullForm P b) (b+l))))))

/-- Das Paar der Kennzahlen eines Schlüssels. -/
noncomputable def pairKey (P : First d) (a : LineKey P) :
    Fin (2^d) × Fin (2^d) :=
  (covecEquiv d a.l, covecEquiv d a.b)

/-- Die erste Komponente ist die Kennzahl der ersten Linearform. -/
theorem pairKey_fst_val (P : First d) (a : LineKey P) :
    (pairKey P a).1.val = covecCode a.l :=
  covecEquiv_val a.l

/-- Die zweite Komponente ist die Kennzahl der zweiten Linearform. -/
theorem pairKey_snd_val (P : First d) (a : LineKey P) :
    (pairKey P a).2.val = covecCode a.b :=
  covecEquiv_val a.b

/-- Ein Schlüssel ist durch das Paar seiner Kennzahlen bestimmt. -/
theorem pairKey_inj (P : First d) : Function.Injective (pairKey P) := by
  intro a c h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h3 : covecEquiv d a.l = covecEquiv d c.l := h1
  have h4 : covecEquiv d a.b = covecEquiv d c.b := h2
  have hl : a.l = c.l := (covecEquiv d).injective h3
  have hb : a.b = c.b := (covecEquiv d).injective h4
  clear h h1 h2 h3 h4
  rcases a with ⟨l, b, _, _, _, _, _⟩
  rcases c with ⟨l', b', _, _, _, _, _⟩
  change l = l' at hl
  change b = b' at hb
  subst hl
  subst hb
  rfl

/-- Die gültigen Paare sind genau die Kennzahlpaare der Schlüssel. -/
theorem validPair_range {P : First d} {gs : List ℕ}
    (hm : ∀ l : Covec d, applyBits gs (covecCode l) = covecCode (pullForm P l))
    (u : Fin (2^d) × Fin (2^d)) :
    validPair gs u.1.val u.2.val = true ↔ u ∈ Set.range (pairKey P) := by
  constructor
  · intro h
    -- Beide Zahlen werden als Kennzahlen von Linearformen gelesen.
    have hl : covecCode ((covecEquiv d).symm u.1) = u.1.val :=
      covecEquiv_symm_code u.1
    have hb : covecCode ((covecEquiv d).symm u.2) = u.2.val :=
      covecEquiv_symm_code u.2
    have hv : validPair gs (covecCode ((covecEquiv d).symm u.1))
        (covecCode ((covecEquiv d).symm u.2)) = true := by
      rw [hl, hb]
      exact h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (validPair_iff hm _ _).mp hv
    refine ⟨⟨(covecEquiv d).symm u.1, (covecEquiv d).symm u.2,
      h1, h2, h3, h4, h5⟩, ?_⟩
    exact Prod.ext ((covecEquiv d).apply_symm_apply u.1)
      ((covecEquiv d).apply_symm_apply u.2)
  · rintro ⟨a, rfl⟩
    rw [pairKey_fst_val, pairKey_snd_val]
    exact (validPair_iff hm a.l a.b).mpr
      ⟨a.nz, a.ne, a.small, a.fixed, a.stable⟩

end Gruppen2048.Binary.Third.Pairing
