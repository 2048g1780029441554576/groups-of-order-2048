module

public import Gruppen2048.PcSymbol

/-!
# Das zentrale Bit einer angehobenen Präsentation

Im angehobenen Code `liftCode rs bs` steht das Bit `2 ^ rs.length` für den
neuen Erzeuger. Hier wird direkt für die ausgewerteten Zahlen gezeigt, dass
dieses Bit mit allen Bitwörtern vertauscht und sein Quadrat null ist. Eine
Gruppe wird dafür nicht vorausgesetzt.
-/

@[expose] public section

namespace Gruppen2048.PC

open Extension

/-! ### Hilfssätze zur Binärkodierung -/

/-- Unterstes Bit und Rest setzen die Zahl wieder zusammen. -/
private theorem cb_bit_split (n : ℕ) : Nat.bit (n.testBit 0) (n >>> 1) = n := by
  have hs : n >>> 1 = n / 2 := rfl
  rw [Nat.testBit_zero, hs]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hd : decide (n % 2 = 1) = false := decide_eq_false (by omega)
    rw [hd]
    show 2 * (n / 2) = n
    omega
  · have hd : decide (n % 2 = 1) = true := decide_eq_true h
    rw [hd]
    show 2 * (n / 2) + 1 = n
    omega

/-- Verschieben verkürzt die Schranke um ein Bit. -/
private theorem cb_shr_lt {a n : ℕ} (h : a < 2 ^ (n + 1)) : a >>> 1 < 2 ^ n := by
  have hs : a >>> 1 = a / 2 := rfl
  rw [pow_succ] at h
  rw [hs]
  omega

/-- Höhere Zweierpotenzen haben unterstes Bit null. -/
private theorem cb_pow_bit (j : ℕ) : (2 ^ (j + 1)).testBit 0 = false := by
  rw [Nat.testBit_zero]
  exact decide_eq_false (by
    rw [pow_succ]
    omega)

/-- Verschieben senkt den Exponenten einer Zweierpotenz. -/
private theorem cb_pow_shr (j : ℕ) : 2 ^ (j + 1) >>> 1 = 2 ^ j := by
  have hs : 2 ^ (j + 1) >>> 1 = 2 ^ (j + 1) / 2 := rfl
  rw [hs, pow_succ]
  omega

/-! ### Entfaltung von Produkt und Auswertung bei verschwindendem Bit -/

/-- Produkt, falls der linke Faktor das vorderste Element nicht enthält. -/
private theorem cb_mul_left_even (r : Row) (ss : Code) (a b : ℕ)
    (ha : a.testBit 0 = false) :
    mul (r :: ss) a b = Nat.bit (b.testBit 0) (mul ss (a >>> 1) (b >>> 1)) := by
  simp only [mul, ha, Bool.false_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Produkt, falls der rechte Faktor das vorderste Element nicht enthält. -/
private theorem cb_mul_right_even (r : Row) (ss : Code) (a b : ℕ)
    (hb : b.testBit 0 = false) :
    mul (r :: ss) a b = Nat.bit (a.testBit 0)
      (mul ss (a >>> 1)
        (if a.testBit 0 then eval (mul ss) r.images (b >>> 1) else b >>> 1)) := by
  simp only [mul, hb, Bool.xor_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Bei unterstem Bit null wird das vorderste Bild übersprungen. -/
private theorem cb_eval_even (f : ℕ → ℕ → ℕ) (x : ℕ) (xs : List ℕ) (n : ℕ)
    (hn : n.testBit 0 = false) : eval f (x :: xs) n = eval f xs (n >>> 1) := by
  simp only [eval, hn, Bool.false_eq_true, ↓reduceIte]

/-- Null ist linksneutral auf allen Bitwörtern passender Länge. -/
private theorem cb_zero_mul (ss : Code) :
    ∀ y : ℕ, y < 2 ^ ss.length → mul ss 0 y = y := by
  induction ss with
  | nil =>
    intro y hy
    have h : y = 0 := by simpa using hy
    rw [h]
    rfl
  | cons r ss ih =>
    intro y hy
    rw [List.length_cons] at hy
    have hz : (0 : ℕ).testBit 0 = false := by simp
    have hs : (0 : ℕ) >>> 1 = 0 := rfl
    rw [cb_mul_left_even r ss 0 y hz, hs, ih _ (cb_shr_lt hy), cb_bit_split]

/-! ### Das zentrale Bit -/

/-- Die Auswertung an der letzten Stelle liefert das zentrale Bit. -/
theorem eval_last {rs : Code} (bs : ℕ) (xs : List ℕ) :
    eval (mul (liftCode rs bs)) (xs ++ [2 ^ rs.length]) (2 ^ xs.length)
      = 2 ^ rs.length := by
  induction xs with
  | nil =>
    have hz : 2 ^ rs.length < 2 ^ (liftCode rs bs).length := by
      have hp : 0 < 2 ^ rs.length := Nat.two_pow_pos rs.length
      rw [(liftCode_ok rs bs).length, pow_succ]
      omega
    have h1 : (1 : ℕ).testBit 0 = true := by simp
    rw [List.nil_append, List.length_nil, pow_zero]
    simp only [eval, h1, ↓reduceIte]
    exact cb_zero_mul _ _ hz
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons,
      cb_eval_even _ _ _ _ (cb_pow_bit xs.length), cb_pow_shr]
    exact ih

/-- Vertauschbarkeit mit allen Größen als Argumenten, für die Induktion. -/
private theorem cb_comm (rs : Code) : Bounded rs → ∀ bs x : ℕ,
    x < 2 ^ (rs.length + 1) →
      mul (liftCode rs bs) x (2 ^ rs.length)
        = mul (liftCode rs bs) (2 ^ rs.length) x := by
  induction rs with
  | nil =>
    intro _ bs x hx
    have h2 : x < 2 := hx
    have h : x = 0 ∨ x = 1 := by omega
    have hL : liftCode [] bs = [⟨0, []⟩] := rfl
    rw [hL, List.length_nil, pow_zero]
    rcases h with h | h
    · rw [h]
      decide
    · rw [h]
  | cons r rs ih =>
    intro hb bs x hx
    have hb' : Bounded rs ∧ r.images.length = rs.length ∧
        r.sq < 2 ^ rs.length ∧ ∀ y ∈ r.images, y < 2 ^ rs.length := hb
    obtain ⟨hrs, hlen, _, _⟩ := hb'
    rw [List.length_cons] at hx ⊢
    have hL : liftCode (r :: rs) bs =
        putRow rs.length r bs :: liftCode rs (bs >>> (r.images.length + 1)) := rfl
    -- Die Bilderliste der angehobenen Zeile endet mit dem zentralen Bit.
    obtain ⟨us, hus, hw⟩ := putImages_ok rs.length r.images (bs >>> 1)
    have hul : us.length = rs.length := by rw [← hw.length_eq, hlen]
    have hi : (putRow rs.length r bs).images = us ++ [2 ^ rs.length] := hus
    -- Also lässt die Konjugation mit dem vordersten Element dieses Bit fest.
    have he : eval (mul (liftCode rs (bs >>> (r.images.length + 1))))
        (putRow rs.length r bs).images (2 ^ rs.length) = 2 ^ rs.length := by
      have h := eval_last (rs := rs) (bs >>> (r.images.length + 1)) us
      rw [hul] at h
      rw [hi]
      exact h
    rw [hL, cb_mul_right_even _ _ _ _ (cb_pow_bit rs.length),
      cb_mul_left_even _ _ _ _ (cb_pow_bit rs.length), cb_pow_shr,
      he, ite_self, ih hrs _ _ (cb_shr_lt hx)]

/-- Das zentrale Bit vertauscht mit jedem Bitwort des angehobenen Codes. -/
theorem mul_last_comm {rs : Code} (hb : Bounded rs) (bs : ℕ) (x : ℕ)
    (hx : x < 2 ^ (rs.length + 1)) :
    mul (liftCode rs bs) x (2 ^ rs.length)
      = mul (liftCode rs bs) (2 ^ rs.length) x :=
  cb_comm rs hb bs x hx

/-- Das Quadrat des zentralen Bits ist das leere Wort. -/
theorem mul_last_sq (rs : Code) (bs : ℕ) :
    mul (liftCode rs bs) (2 ^ rs.length) (2 ^ rs.length) = 0 := by
  induction rs generalizing bs with
  | nil =>
    have hL : liftCode [] bs = [⟨0, []⟩] := rfl
    rw [hL, List.length_nil, pow_zero]
    decide
  | cons r rs ih =>
    have hL : liftCode (r :: rs) bs =
        putRow rs.length r bs :: liftCode rs (bs >>> (r.images.length + 1)) := rfl
    rw [List.length_cons, hL, cb_mul_left_even _ _ _ _ (cb_pow_bit rs.length),
      cb_pow_bit, cb_pow_shr]
    exact (congrArg (Nat.bit false) (ih (bs >>> (r.images.length + 1)))).trans rfl

end Gruppen2048.PC
