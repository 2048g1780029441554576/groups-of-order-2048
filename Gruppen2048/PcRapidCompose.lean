module

public import Gruppen2048.PcMarkQuick

/-!
# Schnelle Verkettung von Bilderlisten

Die Verkettung `compose rs a b` wertet jedes Wort aus `b` an den Bildern `a`
aus. Sind alle Einträge von `a` Normalwörter, so darf dabei die beschleunigte
Multiplikation verwendet werden. Zusätzlich bricht die Auswertung ab, sobald
das restliche Wort `0` oder `1` ist. Dadurch entfallen insbesondere alle
Multiplikationen mit dem neutralen Element von links am Ende der Rekursion.
Ist die Schranke verletzt, wird auf die gewöhnliche Verkettung zurückgegriffen,
so dass die Gleichheit ohne Voraussetzung an `a` und `b` gilt.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-! ### Definitionen -/

/-- Auswertung eines Bitworts mit der beschleunigten Multiplikation und
vorzeitigem Abbruch bei den Restwörtern `0` und `1`. -/
def rapidEval (rs : Code) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, n =>
    if n = 0 then 0
    else if n = 1 then x
    else if n.testBit 0 then Quick.fast rs (rapidEval rs xs (n >>> 1)) x
    else rapidEval rs xs (n >>> 1)

/-- Schnelle Verkettung zweier Bilderlisten. Die Schranke für die Einträge
von `a` wird einmal geprüft, andernfalls wird gewöhnlich verkettet. -/
def rapidCompose (rs : Code) (a b : Images) : Images :=
  if a.all (fun i => decide (i < 2 ^ rs.length)) then b.map (rapidEval rs a)
  else compose rs a b

/-! ### Rechnen mit dem leeren Wort -/

/-- Eine Zahl entsteht aus ihrem untersten Bit und dem verschobenen Rest. -/
theorem rapid_bit_split (n : ℕ) : Nat.bit (n.testBit 0) (n >>> 1) = n := by
  have hs : n >>> 1 = n / 2 := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
  rw [Nat.bit_val, hs, Nat.testBit_zero]
  by_cases h : n % 2 = 1
  · rw [decide_eq_true h, Bool.toNat_true]
    omega
  · rw [decide_eq_false h, Bool.toNat_false]
    omega

/-- Das leere Wort ist linksneutral für alle Normalwörter. Hierfür wird keine
Voraussetzung an den Code benötigt. -/
theorem rapid_zero_mul (ss : Code) :
    ∀ y : ℕ, y < 2 ^ ss.length → mul ss 0 y = y := by
  induction ss with
  | nil =>
    intro y hy
    have h : y = 0 := by simpa using hy
    subst h
    rfl
  | cons r ss ih =>
    intro y hy
    have hz : (0 : ℕ).testBit 0 = false := by simp
    have hs : (0 : ℕ) >>> 1 = 0 := rfl
    have hlt : y >>> 1 < 2 ^ ss.length := by
      rw [List.length_cons, pow_succ] at hy
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      omega
    simp only [mul, hz, hs, Bool.false_and, Bool.false_xor,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih _ hlt, rapid_bit_split]

/-- Das leere Wort wird bei jeder Produktregel zu `0` ausgewertet. -/
theorem rapid_eval_zero (f : ℕ → ℕ → ℕ) (a : List ℕ) : eval f a 0 = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hz : (0 : ℕ).testBit 0 = false := by simp
    have hs : (0 : ℕ) >>> 1 = 0 := rfl
    simp only [eval, hz, hs, Bool.false_eq_true, ↓reduceIte, ih]

/-! ### Korrektheit -/

variable {G : Type} [Group G] {rs : Code} {xs : List G}

/-- Bei beschränkten Bildern stimmt die schnelle Auswertung für jedes Wort
mit der gewöhnlichen Auswertung überein. -/
theorem rapidEval_eq (hp : Presents rs xs) (hb : Bounded rs)
    (a : List ℕ) (ha : ∀ i ∈ a, i < 2 ^ rs.length) (n : ℕ) :
    rapidEval rs a n = eval (mul rs) a n := by
  induction a generalizing n with
  | nil => rfl
  | cons x a ih =>
    rw [List.forall_mem_cons] at ha
    by_cases h0 : n = 0
    · -- Das leere Wort ergibt auf beiden Seiten `0`.
      rw [rapidEval, if_pos h0, h0, rapid_eval_zero]
    · by_cases h1 : n = 1
      · -- Hier entfällt genau eine Multiplikation mit `0` von links.
        have hb1 : (1 : ℕ).testBit 0 = true := by simp
        have hs1 : (1 : ℕ) >>> 1 = 0 := rfl
        rw [rapidEval, if_neg h0, if_pos h1, h1, eval, if_pos hb1, hs1,
          rapid_eval_zero, rapid_zero_mul rs x ha.1]
      · -- Im allgemeinen Fall genügt die Korrektheit der schnellen Multiplikation.
        rw [rapidEval, if_neg h0, if_neg h1, eval, ih ha.2]
        split
        · exact Quick.fast_eq hp.rels hp.unique hb _ _ (hb.eval_lt ha.2 _) ha.1
        · rfl

/-- Die schnelle Verkettung stimmt stets mit der gewöhnlichen überein. -/
theorem rapidCompose_eq (hp : Presents rs xs) (hb : Bounded rs) (a b : Images) :
    rapidCompose rs a b = compose rs a b := by
  unfold rapidCompose
  split
  · rename_i h
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    show b.map (rapidEval rs a) = b.map (eval (mul rs) a)
    exact List.map_congr_left fun n _ => rapidEval_eq hp hb a h n
  · rfl

end Gruppen2048.PC.Mark
