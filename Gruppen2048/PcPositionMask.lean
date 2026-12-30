module

public import Gruppen2048.PcDirectTerminal
public import Gruppen2048.PcDirectImages

/-!
# Bitmaske für direkte Endstellen einer zentralen Erweiterung

Ist die Stelle `i` eines Codes bereits direkt abspaltbar, so hängt dieselbe
Eigenschaft der angehobenen Präsentation nur von bestimmten Erweiterungsbits ab.
Diese Bits werden in einer einzigen Maske gesammelt: für jede Zeile vor der
Stelle `i` genau ein Bildbit, für die Zeile `i` selbst alle Bits der Zeile.
-/

@[expose] public section

namespace Gruppen2048.PC

open Extension Mark

/-- Maske aller Erweiterungsbits, die an der Stelle `i` verschwinden müssen. -/
def positionMask : Code → ℕ → ℕ
  | [], _ => 0
  | _ :: rs, 0 => 2 ^ (rs.length + 1) - 1
  | r :: rs, i + 1 => 2 ^ (i + 1) ||| (positionMask rs i <<< (r.images.length + 1))

/-- Eine verschobene Maske prüft die verschobenen Bits. -/
private theorem position_and_shift_zero (a b k : ℕ) :
    a &&& (b <<< k) = 0 ↔ (a >>> k) &&& b = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hh := congrArg (fun x : ℕ => x.testBit (k + i)) h
    simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : k ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      have hh := congrArg (fun x : ℕ => x.testBit j) h
      simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] using hh
    · simp [Nat.testBit_and, Nat.testBit_shiftLeft, hi]

/-- Die Maske `2 ^ n - 1` prüft genau die untersten `n` Bits. -/
private theorem position_and_low_zero (b n : ℕ) :
    b &&& (2 ^ n - 1) = 0 ↔ ∀ j < n, b.testBit j = false := by
  constructor
  · intro h j hj
    have hh : (b &&& (2 ^ n - 1)).testBit j = false := by
      rw [h]
      exact Nat.zero_testBit j
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at hh
    simpa [hj] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hj : j < n
    · simp [h j hj]
    · simp [hj]

/-- Ein angehobenes Wort ist genau dann unverändert, wenn sein Bit null ist. -/
private theorem position_putWord_eq_self (n a c : ℕ) :
    putWord n a c = a ↔ c.testBit 0 = false := by
  unfold putWord
  cases c.testBit 0 <;> simp

/-- Der Test an der vordersten Stelle als Aussage. -/
private theorem position_terminal_zero (r : Row) (rs : Code) :
    directTerminal (r :: rs) 0 = true ↔ r.sq = 0 ∧ r.images = ident rs.length := by
  simp only [directTerminal, Bool.and_eq_true, beq_iff_eq]

/-- Der Test an einer späteren Stelle als Aussage. -/
private theorem position_terminal_succ (r : Row) (rs : Code) (i : ℕ) :
    directTerminal (r :: rs) (i + 1) = true ↔
      directTerminal rs i = true ∧ r.images[i]! = 2 ^ i := by
  simp only [directTerminal, Bool.and_eq_true, beq_iff_eq]

/-- An der vordersten Stelle müssen alle Bits der ersten Zeile null sein. -/
theorem and_positionMask_zero (r : Row) (rs : Code) (b : ℕ) :
    b &&& positionMask (r :: rs) 0 = 0 ↔
      ∀ j < rs.length + 1, b.testBit j = false := by
  rw [positionMask]
  exact position_and_low_zero b (rs.length + 1)

/-- Zerlegung der Maske in ein Bildbit der ersten Zeile und die Restmaske. -/
theorem and_positionMask_succ (r : Row) (rs : Code) (i b : ℕ) :
    b &&& positionMask (r :: rs) (i + 1) = 0 ↔ b.testBit (i + 1) = false ∧
      (b >>> (r.images.length + 1)) &&& positionMask rs i = 0 := by
  rw [positionMask, Nat.and_or_distrib_left, Nat.or_eq_zero_iff,
    position_and_shift_zero, Nat.and_two_pow]
  cases b.testBit (i + 1) <;> simp

/-- Das `i`-te Bild einer angehobenen Zeile bleibt genau dann der `i`-te
Erzeuger, wenn das Bit `i + 1` der Zeile null ist. -/
theorem putRow_image_eq_iff (n : ℕ) (r : Row) (i b : ℕ)
    (hi : i < r.images.length) (h : r.images[i]! = 2 ^ i) :
    (putRow n r b).images[i]! = 2 ^ i ↔ b.testBit (i + 1) = false := by
  have he : (b >>> 1 >>> i).testBit 0 = b.testBit (i + 1) := by
    rw [← Nat.shiftRight_add, Nat.testBit_shiftRight]
    exact congrArg (fun j : ℕ => b.testBit j) (by omega)
  change (putImages n r.images (b >>> 1))[i]! = 2 ^ i ↔ _
  rw [putImages_index hi, h, position_putWord_eq_self, he]

/-- Eine direkte Endstelle bleibt beim Anheben genau dann erhalten, wenn alle
Bits der zugehörigen Maske verschwinden. -/
theorem directTerminal_lift {rs : Code} {i : ℕ} (hb : Bounded rs)
    (hi : i < rs.length) (h : directTerminal rs i = true) (b : ℕ) :
    directTerminal (liftCode rs b) i = true ↔ b &&& positionMask rs i = 0 := by
  -- Stelle und Bitfolge müssen in der Induktion frei bleiben.
  have key : ∀ (rs : Code) (i b : ℕ), Bounded rs → i < rs.length →
      directTerminal rs i = true →
      (directTerminal (liftCode rs b) i = true ↔ b &&& positionMask rs i = 0) := by
    intro rs
    induction rs with
    | nil =>
      intro i b _ hi _
      exact absurd hi (Nat.not_lt_zero i)
    | cons r rs ih =>
      intro i b hb hi h
      cases i with
      | zero =>
        -- Die erste Zeile ist trivial, also entscheidet `putRow_ident`.
        obtain ⟨sq, images⟩ := r
        obtain ⟨hs, him⟩ := (position_terminal_zero _ _).mp h
        change sq = 0 at hs
        change images = ident rs.length at him
        subst hs
        subst him
        rw [liftCode, position_terminal_zero, liftCode_length]
        exact (putRow_ident rs.length b).trans (and_positionMask_zero _ rs b).symm
      | succ i =>
        -- Ein Bildbit der ersten Zeile, der Rest folgt aus der Induktion.
        obtain ⟨ht, him⟩ := (position_terminal_succ r rs i).mp h
        have hi' : i < rs.length := by
          rw [List.length_cons] at hi
          omega
        have hlen : r.images.length = rs.length := hb.2.1
        have hil : i < r.images.length := by omega
        rw [liftCode, position_terminal_succ, ih i _ hb.1 hi' ht,
          and_positionMask_succ, putRow_image_eq_iff rs.length r i b hil him]
        exact and_comm
  exact key rs i b hb hi h

/-- Berechenbare Fassung: der Test des angehobenen Codes ist ein Maskentest. -/
theorem directTerminal_lift_eq {rs : Code} {i : ℕ} (hb : Bounded rs)
    (hi : i < rs.length) (h : directTerminal rs i = true) (b : ℕ) :
    directTerminal (liftCode rs b) i = (b &&& positionMask rs i == 0) :=
  Bool.eq_iff_iff.mpr ((directTerminal_lift hb hi h b).trans beq_iff_eq.symm)

end Gruppen2048.PC
