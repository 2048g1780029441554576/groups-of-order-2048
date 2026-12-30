module

public import Gruppen2048.CubicFoldFrame

/-! Kanonische Bitmaske eines erzeugten Unterraums. Das Bit an der Stelle `x`
ist genau dann gesetzt, wenn `x` unterhalb von `2^(d+1)` liegt und einen Vektor
des Unterraums kodiert. Zwei Listen haben daher genau dann dieselbe Maske,
wenn sie denselben Unterraum erzeugen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

/-- Die Bitmaske aller Linearkombinationen der Einträge von `xs`,
jeweils auf `d+1` Bits beschränkt. -/
def spanMask (d : ℕ) (xs : List ℕ) : ℕ :=
  (List.range (2^xs.length)).foldr
    (fun r b => (2^(applyBits xs r % 2^(d+1))) ||| b) 0

/-- Die gepackte Kombination der Einträge kodiert die Linearkombination
der zugehörigen Zielvektoren. -/
theorem basisAt_apply (d : ℕ) (xs : List ℕ) (r : ℕ) :
    unpack (d+1) (applyBits xs r) =
      targetMap d (liftCombine (basisAt d xs) (unpack xs.length r)) := by
  rw [unpack_applyBits (d := d+1) (cols := xs) (n := xs.length) (h := rfl) (x := r)]
  change (∑ j : Fin xs.length, unpack xs.length r j • unpack (d+1) (xs[j.val]!)) =
    targetMap d (∑ j : Fin xs.length, unpack xs.length r j • basisAt d xs j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [basisAt_unpack d xs j]
  exact (map_smul (targetMap d) _ _).symm

/-- Eine Zweierpotenz hat genau ein gesetztes Bit. -/
theorem testBit_pow_iff (a x : ℕ) : (2^a).testBit x = true ↔ a = x := by
  by_cases h : a = x
  · subst h
    exact iff_of_true (by rw [Nat.testBit_two_pow_self]) rfl
  · exact iff_of_false (by rw [Nat.testBit_two_pow_of_ne h]; exact Bool.false_ne_true) h

/-- Die Veroderung von Zweierpotenzen hat genau an den Stellen der
vorkommenden Exponenten gesetzte Bits. -/
theorem testBit_foldr_pow (f : ℕ → ℕ) (l : List ℕ) (x : ℕ) :
    (l.foldr (fun r b => (2^(f r)) ||| b) 0).testBit x = true ↔
      ∃ r ∈ l, f r = x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih,
      testBit_pow_iff, List.mem_cons, exists_eq_or_imp]

/-- Die gesetzten Bits der Maske sind genau die Kodierungen der Vektoren
des erzeugten Unterraums. -/
theorem spanMask_testBit (d : ℕ) (xs : List ℕ) (x : ℕ) :
    (spanMask d xs).testBit x = true ↔
      x < 2^(d+1) ∧ (targetCodec d).symm (unpack (d+1) x) ∈ carrier d xs := by
  refine (testBit_foldr_pow (fun r => applyBits xs r % 2^(d+1))
    (List.range (2^xs.length)) x).trans ?_
  constructor
  · rintro ⟨r, _, hr⟩
    have hx : applyBits xs r % 2^(d+1) = x := hr
    clear hr
    subst hx
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    rw [mod_unpacked (d+1) (applyBits xs r), basisAt_apply d xs r,
      ← basisAt_range d xs]
    exact LinearMap.mem_range.mpr ⟨unpack xs.length r,
      ((targetCodec d).symm_apply_apply
        (liftCombine (basisAt d xs) (unpack xs.length r))).symm⟩
  · rintro ⟨hx, hm⟩
    rw [← basisAt_range d xs] at hm
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hm
    -- Der Koeffizientenvektor besitzt eine Kodierung unterhalb von 2^length.
    obtain ⟨⟨r, hr⟩, hrv⟩ := (unpack_bijective xs.length).2 v
    have hu : unpack xs.length r = v := hrv
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    change applyBits xs r % 2^(d+1) = x
    apply unpack_inj (k := d+1) (Nat.mod_lt _ (Nat.two_pow_pos _)) hx
    rw [mod_unpacked (d+1) (applyBits xs r), basisAt_apply d xs r, hu, hv]
    exact (targetCodec d).apply_symm_apply (unpack (d+1) x)

/-- Listen mit demselben erzeugten Unterraum haben dieselbe Maske. -/
theorem spanMask_eq {d : ℕ} {xs ys : List ℕ} (h : carrier d xs = carrier d ys) :
    spanMask d xs = spanMask d ys := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [spanMask_testBit d xs x, spanMask_testBit d ys x, h]

/-- Umgekehrt bestimmt die Maske den erzeugten Unterraum. -/
theorem carrier_eq_of_spanMask {d : ℕ} {xs ys : List ℕ}
    (h : spanMask d xs = spanMask d ys) : carrier d xs = carrier d ys := by
  apply Submodule.ext
  intro w
  obtain ⟨⟨x, hx⟩, hxw⟩ := (unpack_bijective (d+1)).2 (targetCodec d w)
  have hu : unpack (d+1) x = targetCodec d w := hxw
  have hw : (targetCodec d).symm (unpack (d+1) x) = w := by
    rw [hu, LinearEquiv.symm_apply_apply]
  have hxs := spanMask_testBit d xs x
  have hys := spanMask_testBit d ys x
  rw [hw] at hxs hys
  rw [h] at hxs
  have he := hxs.symm.trans hys
  exact ⟨fun hm => (he.mp ⟨hx, hm⟩).2, fun hm => (he.mpr ⟨hx, hm⟩).2⟩

/-- Die Maske ist eine vollständige Invariante des erzeugten Unterraums. -/
theorem spanMask_eq_iff {d : ℕ} {xs ys : List ℕ} :
    spanMask d xs = spanMask d ys ↔ carrier d xs = carrier d ys :=
  ⟨carrier_eq_of_spanMask, spanMask_eq⟩

end Gruppen2048.Binary.Third.Pairing.Fold
