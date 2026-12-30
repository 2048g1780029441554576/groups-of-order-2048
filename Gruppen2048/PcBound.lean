module

public import Gruppen2048.PcBase
public import Mathlib.Logic.Equiv.Defs

/-! Schranken für das Rechnen mit binären polyzyklischen Präsentationen.
Produkte und Auswertungen beschränkter Codes bleiben unterhalb der Ordnung
`2 ^ rs.length`. Dazu kommen Rechenregeln für die Binärkodierung der
Normalwörter: Zerlegung in unterstes Bit und Rest, Reduktion modulo der
Ordnung und Auswertung an Zweierpotenzen. -/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Arithmetik der Binärkodierung -/

/-- Rechtsverschiebung um eins ist Halbieren. -/
theorem shr_one_eq (a : ℕ) : a >>> 1 = a / 2 := by
  rfl

/-- Der Zahlwert eines Bits ist höchstens eins. -/
theorem bit_toNat_le (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

/-- Anhängen eines untersten Bits als lineare Formel. -/
theorem bit_eq_add (b : Bool) (n : ℕ) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> rfl

/-- Das unterste Bit als Rest modulo zwei. -/
theorem testBit_zero_toNat (n : ℕ) : (n.testBit 0).toNat = n % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Verschieben verkürzt die Schranke um ein Bit. -/
theorem shr_one_lt {a n : ℕ} (h : a < 2 ^ (n + 1)) : a >>> 1 < 2 ^ n := by
  rw [pow_succ] at h
  rw [shr_one_eq]
  omega

/-- Anhängen eines Bits verlängert die Schranke um ein Bit. -/
theorem bit_lt_pow_succ {b : Bool} {n k : ℕ} (h : n < 2 ^ k) :
    Nat.bit b n < 2 ^ (k + 1) := by
  have hb := bit_toNat_le b
  rw [bit_eq_add, pow_succ]
  omega

/-- Unterstes Bit und Rest setzen die Zahl wieder zusammen. -/
theorem bit_testBit_shr (n : ℕ) : Nat.bit (n.testBit 0) (n >>> 1) = n := by
  rw [bit_eq_add, testBit_zero_toNat, shr_one_eq]
  omega

/-- Verschieben entfernt das angehängte Bit. -/
theorem shr_one_bit (b : Bool) (n : ℕ) : Nat.bit b n >>> 1 = n := by
  have hb := bit_toNat_le b
  rw [shr_one_eq, bit_eq_add]
  omega

/-- Das angehängte Bit ist das unterste Bit. -/
theorem testBit_zero_of_bit (b : Bool) (n : ℕ) : (Nat.bit b n).testBit 0 = b := by
  rw [Nat.testBit_zero, bit_eq_add]
  cases b
  · exact decide_eq_false (by
      show ¬ ((2 * n + 0) % 2 = 1)
      omega)
  · exact decide_eq_true (by
      show (2 * n + 1) % 2 = 1
      omega)

/-- Halbieren vertauscht mit der Reduktion modulo `P * 2` beziehungsweise `P`. -/
theorem mod_mul_two_div_two (u P : ℕ) (hP : 0 < P) :
    u % (P * 2) / 2 = u / 2 % P := by
  have h1 : P * 2 * (u / (P * 2)) + u % (P * 2) = u := Nat.div_add_mod u (P * 2)
  have h2 : u % (P * 2) < P * 2 := Nat.mod_lt u (by omega)
  have h3 : P * 2 * (u / (P * 2)) = 2 * (P * (u / (P * 2))) := by
    rw [Nat.mul_comm P 2, Nat.mul_assoc]
  have e : u / 2 = u % (P * 2) / 2 + P * (u / (P * 2)) := by omega
  rw [e, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Reduktion modulo einer positiven Zweierpotenz erhält das unterste Bit. -/
theorem testBit_zero_mod_pow_succ (u k : ℕ) :
    (u % 2 ^ (k + 1)).testBit 0 = u.testBit 0 := by
  have h : u % 2 ^ (k + 1) % 2 = u % 2 := by
    rw [pow_succ]
    exact Nat.mod_mod_of_dvd u (Nat.dvd_mul_left 2 (2 ^ k))
  rw [Nat.testBit_zero, Nat.testBit_zero, h]

/-- Verschieben vertauscht mit der Reduktion modulo Zweierpotenzen. -/
theorem shr_one_mod_pow_succ (u k : ℕ) :
    (u % 2 ^ (k + 1)) >>> 1 = (u >>> 1) % 2 ^ k := by
  rw [shr_one_eq, shr_one_eq, pow_succ]
  exact mod_mul_two_div_two u (2 ^ k) (Nat.two_pow_pos k)

/-- Höhere Zweierpotenzen haben unterstes Bit null. -/
theorem testBit_zero_pow_succ (j : ℕ) : (2 ^ (j + 1)).testBit 0 = false := by
  rw [Nat.testBit_zero]
  exact decide_eq_false (by
    rw [pow_succ]
    omega)

/-- Verschieben senkt den Exponenten einer Zweierpotenz. -/
theorem shr_one_pow_succ (j : ℕ) : 2 ^ (j + 1) >>> 1 = 2 ^ j := by
  rw [shr_one_eq, pow_succ]
  omega

/-! ### Schranken für Auswertung und Produkt -/

/-- Eine Fallunterscheidung bleibt unter einer gemeinsamen Schranke. -/
theorem ite_lt_bound {p : Prop} [Decidable p] {x y B : ℕ}
    (hx : x < B) (hy : y < B) : (if p then x else y) < B := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact hx
  · rw [ite_eq_right hp]
    exact hy

/-- Erhält die Produktregel eine Schranke, so auch die Auswertung. -/
theorem eval_lt_of_closed {f : ℕ → ℕ → ℕ} {B : ℕ} (hB : 0 < B)
    (hf : ∀ a b : ℕ, a < B → b < B → f a b < B)
    (ys : List ℕ) (hy : ∀ y ∈ ys, y < B) (n : ℕ) : eval f ys n < B := by
  have key : ∀ zs : List ℕ, (∀ y ∈ zs, y < B) → ∀ m : ℕ, eval f zs m < B := by
    intro zs
    induction zs with
    | nil =>
      intro _ m
      simp only [eval]
      exact hB
    | cons z zs ih =>
      intro hz m
      have hrest : ∀ k : ℕ, eval f zs k < B :=
        ih (fun y hy' => hz y (List.mem_cons_of_mem _ hy'))
      have hhead : z < B := hz z (by simp)
      simp only [eval]
      exact ite_lt_bound (hf _ _ (hrest _) hhead) (hrest _)
  exact key ys hy n

/-- Abgeschlossenheit des Produkts, mit allen Größen als Argumenten. -/
theorem mul_lt_of_bounded (rs : Code) : Bounded rs → ∀ a b : ℕ,
    a < 2 ^ rs.length → b < 2 ^ rs.length → mul rs a b < 2 ^ rs.length := by
  induction rs with
  | nil =>
    intro _ a b _ _
    simp [mul]
  | cons r rs ih =>
    intro h a b ha hb
    have h' : Bounded rs ∧ r.images.length = rs.length ∧
        r.sq < 2 ^ rs.length ∧ ∀ x ∈ r.images, x < 2 ^ rs.length := h
    obtain ⟨hrs, _, hsq, him⟩ := h'
    have hf := ih hrs
    simp only [List.length_cons] at ha hb ⊢
    have hx : a >>> 1 < 2 ^ rs.length := shr_one_lt ha
    have hy : b >>> 1 < 2 ^ rs.length := shr_one_lt hb
    -- Der konjugierte Rest des zweiten Faktors bleibt beschränkt.
    have hu : (if a.testBit 0 then eval (mul rs) r.images (b >>> 1) else b >>> 1)
        < 2 ^ rs.length :=
      ite_lt_bound
        (eval_lt_of_closed (Nat.two_pow_pos _) hf r.images him (b >>> 1)) hy
    have hv := hf _ _ hx hu
    simp only [mul]
    exact bit_lt_pow_succ (ite_lt_bound (hf _ _ hv hsq) hv)

/-- Das Produkt zweier Bitwörter eines beschränkten Codes ist wieder ein
Bitwort derselben Länge. -/
theorem Bounded.mul_lt {rs : Code} (h : Bounded rs) {a b : ℕ}
    (ha : a < 2 ^ rs.length) (hb : b < 2 ^ rs.length) :
    mul rs a b < 2 ^ rs.length :=
  mul_lt_of_bounded rs h a b ha hb

/-- Die Auswertung beschränkter Bilder bleibt beschränkt. -/
theorem Bounded.eval_lt {rs : Code} (h : Bounded rs) {ys : List ℕ}
    (hy : ∀ y ∈ ys, y < 2 ^ rs.length) (n : ℕ) :
    eval (mul rs) ys n < 2 ^ rs.length :=
  eval_lt_of_closed (Nat.two_pow_pos _) (mul_lt_of_bounded rs h) ys hy n

/-! ### Zerlegung der Indexmenge -/

/-- Zerlegung eines Bitworts in den verschobenen Rest und das unterste Bit. -/
def splitFin (n : ℕ) : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ n) × Bool where
  toFun i := (⟨i.val >>> 1, shr_one_lt i.isLt⟩, i.val.testBit 0)
  invFun p := ⟨Nat.bit p.2 p.1.val, bit_lt_pow_succ p.1.isLt⟩
  left_inv := by
    intro i
    apply Fin.ext
    exact bit_testBit_shr i.val
  right_inv := by
    rintro ⟨x, b⟩
    exact Prod.ext (Fin.ext (shr_one_bit b x.val)) (testBit_zero_of_bit b x.val)

@[simp]
theorem splitFin_fst (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    (splitFin n i).1.val = i.val >>> 1 := rfl

@[simp]
theorem splitFin_snd (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    (splitFin n i).2 = i.val.testBit 0 := rfl

@[simp]
theorem splitFin_symm (n : ℕ) (p : Fin (2 ^ n) × Bool) :
    ((splitFin n).symm p).val = Nat.bit p.2 p.1.val := rfl

/-! ### Normalwörter -/

/-- Das Bitwort null liefert das neutrale Element. -/
private theorem word_nil_bit {G : Type} [Group G] (xs : List G) :
    word xs 0 = 1 := by
  induction xs with
  | nil => simp only [word]
  | cons x xs ih => simp [word, ih]

/-- Nur die untersten `xs.length` Bits gehen in das Normalwort ein. -/
theorem word_mod {G : Type} [Group G] (xs : List G) (u : ℕ) :
    word xs (u % 2 ^ xs.length) = word xs u := by
  induction xs generalizing u with
  | nil => simp only [word]
  | cons x xs ih =>
    have h0 := testBit_zero_mod_pow_succ u xs.length
    have h1 := shr_one_mod_pow_succ u xs.length
    simp only [List.length_cons, word, h0, h1, ih]

/-- Eine Zweierpotenz kodiert genau ein Element der Folge. -/
theorem word_single {G : Type} [Group G] (xs : List G) (j : ℕ)
    (hj : j < xs.length) : word xs (2 ^ j) = xs[j] := by
  induction xs generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases j with
    | zero => simp [word, word_nil_bit]
    | succ j =>
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      have h0 := testBit_zero_pow_succ j
      have h1 := shr_one_pow_succ j
      have e : word (x :: xs) (2 ^ (j + 1)) = word xs (2 ^ j) := by
        simp only [word, h0, h1, Bool.false_eq_true, ↓reduceIte]
      exact e.trans (ih j hj')

end Gruppen2048.PC
