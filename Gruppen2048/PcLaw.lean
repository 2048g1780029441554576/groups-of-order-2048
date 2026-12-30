module

public import Gruppen2048.PcBase
public import Mathlib.Algebra.Group.Hom.Defs

/-! Korrektheit der Produktregel für binäre polyzyklische Präsentationen.
In jeder Gruppe, deren Elemente die Dreiecksrelationen erfüllen, ist die
Auswertung von Bitwörtern mit der berechneten Multiplikation verträglich.
Schranken an die Bitwörter werden dafür nicht benötigt. -/

@[expose] public section

namespace Gruppen2048.PC

variable {G : Type} [Group G]

/-! ### Rekursionsgleichungen -/

private theorem word_cons (x : G) (xs : List G) (n : ℕ) :
    word (x :: xs) n =
      if n.testBit 0 then word xs (n >>> 1) * x else word xs (n >>> 1) := rfl

private theorem eval_cons (f : ℕ → ℕ → ℕ) (y : ℕ) (ys : List ℕ) (n : ℕ) :
    eval f (y :: ys) n =
      if n.testBit 0 then f (eval f ys (n >>> 1)) y else eval f ys (n >>> 1) := rfl

private theorem mul_cons (r : Row) (rs : Code) (a b : ℕ) :
    mul (r :: rs) a b =
      Nat.bit (a.testBit 0 ^^ b.testBit 0)
        (if a.testBit 0 && b.testBit 0 then
          mul rs (mul rs (a >>> 1)
            (if a.testBit 0 then eval (mul rs) r.images (b >>> 1) else b >>> 1)) r.sq
        else
          mul rs (a >>> 1)
            (if a.testBit 0 then eval (mul rs) r.images (b >>> 1) else b >>> 1)) := rfl

private theorem relations_cons {r : Row} {rs : Code} {x : G} {xs : List G} :
    Relations (r :: rs) (x :: xs) ↔
      Relations rs xs ∧ x ^ 2 = word xs r.sq ∧
        xs.map (fun y => x * y * x⁻¹) = r.images.map (word xs) := Iff.rfl

/-- Auswertung eines Bitworts, das durch Anhängen eines niedrigsten Bits entsteht. -/
private theorem word_cons_bit (x : G) (xs : List G) (c : Bool) (n : ℕ) :
    word (x :: xs) (Nat.bit c n) = if c then word xs n * x else word xs n := by
  have h0 : (Nat.bit c n).testBit 0 = c := by
    cases c
    · have h : (2 * n) % 2 = 0 := by omega
      show (2 * n).testBit 0 = false
      simp [Nat.testBit_zero, h]
    · have h : (2 * n + 1) % 2 = 1 := by omega
      show (2 * n + 1).testBit 0 = true
      simp [Nat.testBit_zero, h]
  have h1 : Nat.bit c n >>> 1 = n := by
    cases c
    · show (2 * n) >>> 1 = n
      omega
    · show (2 * n + 1) >>> 1 = n
      omega
  rw [word_cons, h0, h1]

/-! ### Allgemeine Eigenschaften der Auswertung -/

/-- Das Nullwort wird zum neutralen Element ausgewertet. -/
theorem word_zero (xs : List G) : word xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [word_cons]
    simp [ih]

/-- Die Auswertung ist mit Homomorphismen verträglich. -/
theorem word_map {H : Type} [Group H] (f : G →* H) (xs : List G) (a : ℕ) :
    word (xs.map f) a = f (word xs a) := by
  induction xs generalizing a with
  | nil => exact (map_one f).symm
  | cons x xs ih =>
    rw [List.map_cons, word_cons, word_cons, ih]
    by_cases h : a.testBit 0 = true
    · rw [ite_eq_left h, ite_eq_left h, map_mul]
    · rw [ite_eq_right h, ite_eq_right h]

/-- Beschreibt `f` das Produkt auf Bitwörtern, so wertet `eval f` eine Liste
von Bildern wie das entsprechende Wort in der Gruppe aus. -/
theorem word_eval_of_mul {xs : List G} {f : ℕ → ℕ → ℕ}
    (hf : ∀ a b, word xs (f a b) = word xs a * word xs b) (ys : List ℕ) (n : ℕ) :
    word xs (eval f ys n) = word (ys.map (word xs)) n := by
  induction ys generalizing n with
  | nil => exact word_zero xs
  | cons y ys ih =>
    rw [List.map_cons, word_cons, eval_cons]
    by_cases h : n.testBit 0 = true
    · rw [ite_eq_left h, ite_eq_left h, hf, ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

/-! ### Folgerungen aus den Relationen -/

/-- Erzeugerfolge und Code haben dieselbe Länge. -/
theorem Relations.length {rs : Code} {xs : List G} (hr : Relations rs xs) :
    xs.length = rs.length := by
  induction rs generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xs => exact False.elim hr
  | cons r rs ih =>
    cases xs with
    | nil => exact False.elim hr
    | cons x xs =>
      have h : xs.length = rs.length := ih (relations_cons.mp hr).1
      rw [List.length_cons, List.length_cons, h]

/-- Hauptsatz: Die berechnete Multiplikation von Bitwörtern entspricht dem
Produkt in jeder Gruppe, in der die Relationen gelten. -/
theorem Relations.word_mul {rs : Code} {xs : List G} (hr : Relations rs xs) (a b : ℕ) :
    word xs (mul rs a b) = word xs a * word xs b := by
  induction rs generalizing xs a b with
  | nil =>
    cases xs with
    | nil => exact (mul_one (1 : G)).symm
    | cons x xs => exact False.elim hr
  | cons r rs ih =>
    cases xs with
    | nil => exact False.elim hr
    | cons x xs =>
      obtain ⟨hs, hq, hc⟩ := relations_cons.mp hr
      -- Produktregel für den Rest der Folge
      have hm : ∀ a b, word xs (mul rs a b) = word xs a * word xs b :=
        fun a b => ih hs a b
      -- Die Bilderliste beschreibt die Konjugation mit `x`
      have hconj : ∀ n, word xs (eval (mul rs) r.images n) = x * word xs n * x⁻¹ := by
        intro n
        let c : G →* G :=
          { toFun := fun y => x * y * x⁻¹
            map_one' := by simp
            map_mul' := fun y z => by simp [mul_assoc] }
        rw [word_eval_of_mul (f := mul rs) hm, ← hc]
        exact word_map c xs n
      rw [mul_cons, word_cons_bit, word_cons x xs a, word_cons x xs b]
      generalize a.testBit 0 = α
      generalize b.testBit 0 = β
      generalize a >>> 1 = A
      generalize b >>> 1 = B
      cases α <;> cases β
      · -- Kein Faktor `x`
        change word xs (mul rs A B) = word xs A * word xs B
        exact hm A B
      · -- `x` nur im rechten Faktor
        change word xs (mul rs A B) * x = word xs A * (word xs B * x)
        rw [hm]
        exact mul_assoc _ _ _
      · -- `x` nur im linken Faktor: Vorbeiziehen durch Konjugation
        change word xs (mul rs A (eval (mul rs) r.images B)) * x =
          word xs A * x * word xs B
        rw [hm, hconj]
        simp [mul_assoc]
      · -- `x` in beiden Faktoren: zusätzlich die Quadratregel
        change word xs (mul rs (mul rs A (eval (mul rs) r.images B)) r.sq) =
          word xs A * x * (word xs B * x)
        rw [hm, hm, hconj, ← hq, pow_two]
        simp [mul_assoc]

/-- Auswertung einer Bilderliste mit der Multiplikation des Codes. -/
theorem Relations.word_eval {rs : Code} {xs : List G} (hr : Relations rs xs)
    (ys : List ℕ) (n : ℕ) :
    word xs (eval (mul rs) ys n) = word (ys.map (word xs)) n :=
  word_eval_of_mul (f := mul rs) (fun a b => Relations.word_mul hr a b) ys n

end Gruppen2048.PC
