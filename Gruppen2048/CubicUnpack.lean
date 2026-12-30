module

public import Gruppen2048.CubicRawBasis
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic

/-!
# Bitvektoren als Indizes binärer Vektoren

Die Zahlen unterhalb von 2^k durchlaufen über ihre Bitdarstellung jeden
Vektor aus Vec k genau einmal. Summen über alle Vektoren werden dadurch zu
Summen über eine Liste natürlicher Zahlen. Umgekehrt bleibt jede gepackte
Bitliste unterhalb der passenden Zweierpotenz.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

/-- Ein Bit ist durch seinen Wert im Zweierkörper bestimmt. -/
theorem bit_scalar_inj (p q : Bool)
    (h : (if p then (1 : F) else 0) = (if q then (1 : F) else 0)) : p = q := by
  revert h
  cases p <;> cases q <;> decide

/-- Unterhalb von 2^k ist eine Zahl durch ihre ersten k Bits bestimmt. -/
theorem unpack_inj {a b k : ℕ} (ha : a < 2^k) (hb : b < 2^k)
    (he : unpack k a = unpack k b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact bit_scalar_inj (a.testBit i) (b.testBit i) (congrFun he ⟨i, hi⟩)
  · -- Ab Position k sind alle Bits beider Zahlen null.
    have hp : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hp)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hp)).symm

/-- Der binäre Vektorraum der Dimension k hat 2^k Elemente. -/
theorem vec_card (k : ℕ) : Fintype.card (Vec k) = 2^k := by
  change Fintype.card (Fin k → ZMod 2) = 2^k
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Jeder Vektor besitzt genau einen Bitvektor unterhalb von 2^k. -/
theorem unpack_bijective (k : ℕ) :
    Function.Bijective (fun u : Fin (2^k) => unpack k u.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, (Fintype.card_fin (2^k)).trans (vec_card k).symm⟩
  intro a b h
  exact Fin.ext (unpack_inj (k := k) a.isLt b.isLt h)

/-- Eine Summe über einen Zahlenbereich als Summe einer Liste. -/
theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ([n].map f).sum = f n := by simp
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
      List.sum_append, hs]

/-- Eine Summe über alle Vektoren läuft über die Zahlen unterhalb von 2^k. -/
theorem unpack_sum (k : ℕ) (w : Vec k → ℕ) :
    (∑ x : Vec k, w x) =
      ((List.range (2^k)).map (fun n => w (unpack k n))).sum := by
  calc
    (∑ x : Vec k, w x) = ∑ u : Fin (2^k), w (unpack k u.val) :=
      ((unpack_bijective k).sum_comp w).symm
    _ = ∑ n ∈ Finset.range (2^k), w (unpack k n) :=
      Fin.sum_univ_eq_sum_range (fun n => w (unpack k n)) (2^k)
    _ = ((List.range (2^k)).map (fun n => w (unpack k n))).sum :=
      sum_range_list (fun n => w (unpack k n)) (2^k)

/-- Eine gepackte Bitliste liegt unterhalb der Zweierpotenz ihrer Länge. -/
theorem pack_bound {α : Type} (f : α → Bool) (xs : List α) :
    pack f xs < 2^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hb : (f x).toNat ≤ 1 := by cases f x <;> decide
    rw [pack, Nat.bit_val, List.length_cons, Nat.pow_succ]
    omega

end Gruppen2048.Binary.Third.Pairing
