module

public import Gruppen2048.CubicBlockBits

/-!
# Kronecker-Produkt von Bitvektoren

Für x mit m Bits und y mit n Bits entsteht das Kronecker-Produkt als XOR
der um j*n verschobenen Kopien von y, wobei j die gesetzten Bits von x
durchläuft. Die Koordinate (j,p) des Ergebnisses ist das Produkt der
Koordinate j von x mit der Koordinate p von y.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

/-- Kronecker-Produkt der unteren m Bits von x mit den unteren n Bits von y. -/
def kron (m n x y : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m+1 => (if x.testBit m then (y % 2^n) <<< (m*n) else 0) ^^^ kron m n x y

theorem kron_zero (n x y : ℕ) : kron 0 n x y = 0 := rfl

theorem kron_succ (m n x y : ℕ) :
    kron (m+1) n x y =
      (if x.testBit m then (y % 2^n) <<< (m*n) else 0) ^^^ kron m n x y := rfl

/-- Das Abschneiden auf n Bits ändert die ersten n Koordinaten nicht. -/
theorem unpack_mod_two_pow (n y : ℕ) (p : Fin n) :
    unpack n (y % 2^n) p = unpack n y p := by
  change (if (y % 2^n).testBit p.val then (1 : F) else 0) =
    if y.testBit p.val then (1 : F) else 0
  rw [Nat.testBit_mod_two_pow, decide_eq_true p.isLt, Bool.true_and]

/-- Ein einzelner Summand belegt genau den Block i. -/
theorem unpack_row {m n : ℕ} (x y : ℕ) (i j : Fin m) (p : Fin n) :
    unpack (m*n) (if x.testBit i.val then (y % 2^n) <<< (i.val*n) else 0)
        (finProdFinEquiv (j,p)) =
      if i = j then unpack m x j * unpack n y p else 0 := by
  by_cases hb : x.testBit i.val = true
  · rw [ite_eq_left hb, shift_block (Nat.mod_lt y (Nat.two_pow_pos n)) i j p,
      unpack_mod_two_pow]
    by_cases hij : i = j
    · have hx : unpack m x j = 1 := by
        rw [← hij]
        change (if x.testBit i.val then (1 : F) else 0) = 1
        exact ite_eq_left hb
      rw [ite_eq_left hij, ite_eq_left hij, hx, one_mul]
    · rw [ite_eq_right hij, ite_eq_right hij]
  · rw [ite_eq_right hb, unpack_zero]
    change (0 : F) = _
    by_cases hij : i = j
    · have hx : unpack m x j = 0 := by
        rw [← hij]
        change (if x.testBit i.val then (1 : F) else 0) = 0
        exact ite_eq_right hb
      rw [ite_eq_left hij, hx, zero_mul]
    · rw [ite_eq_right hij]

/-- Nach t Schritten sind genau die Blöcke mit Index kleiner als t gefüllt. -/
theorem unpack_kron_prefix {m n : ℕ} (x y : ℕ) (j : Fin m) (p : Fin n)
    (t : ℕ) (ht : t ≤ m) :
    unpack (m*n) (kron t n x y) (finProdFinEquiv (j,p)) =
      if j.val < t then unpack m x j * unpack n y p else 0 := by
  induction t with
  | zero =>
    rw [kron_zero, unpack_zero]
    change (0 : F) = _
    rw [ite_eq_right (Nat.not_lt_zero j.val)]
  | succ t ih =>
    have htm : t < m := Nat.lt_of_succ_le ht
    have ih' := ih (Nat.le_of_lt htm)
    have hrow : unpack (m*n) (if x.testBit t then (y % 2^n) <<< (t*n) else 0)
        (finProdFinEquiv (j,p)) =
        if (⟨t, htm⟩ : Fin m) = j then unpack m x j * unpack n y p else 0 :=
      unpack_row x y ⟨t, htm⟩ j p
    rw [kron_succ, unpack_xor, Pi.add_apply, hrow, ih']
    rcases lt_trichotomy j.val t with h | h | h
    · -- Der Block j wurde bereits früher gefüllt.
      have hne : ¬ (⟨t, htm⟩ : Fin m) = j := by
        intro he
        have hv : t = j.val := congrArg Fin.val he
        omega
      have hs : j.val < t + 1 := by omega
      rw [ite_eq_right hne, ite_eq_left h, ite_eq_left hs, zero_add]
    · -- Der Block j wird gerade in diesem Schritt gefüllt.
      have he : (⟨t, htm⟩ : Fin m) = j := Fin.ext h.symm
      have hn : ¬ j.val < t := by omega
      have hs : j.val < t + 1 := by omega
      rw [ite_eq_left he, ite_eq_right hn, ite_eq_left hs, add_zero]
    · -- Der Block j ist noch leer.
      have hne : ¬ (⟨t, htm⟩ : Fin m) = j := by
        intro he
        have hv : t = j.val := congrArg Fin.val he
        omega
      have hn : ¬ j.val < t := by omega
      have hs : ¬ j.val < t + 1 := by omega
      rw [ite_eq_right hne, ite_eq_right hn, ite_eq_right hs, add_zero]

/-- Korrektheit: Die Koordinate (j,p) ist das Produkt der Koordinaten. -/
theorem unpack_kron {m n : ℕ} (x y : ℕ) (j : Fin m) (p : Fin n) :
    unpack (m*n) (kron m n x y) (finProdFinEquiv (j,p)) =
      unpack m x j * unpack n y p :=
  (unpack_kron_prefix x y j p m (Nat.le_refl m)).trans (ite_eq_left j.isLt)

/-- Dieselbe Aussage für einen beliebigen Index des flachen Vektors. -/
theorem unpack_kron_apply {m n : ℕ} (x y : ℕ) (q : Fin (m*n)) :
    unpack (m*n) (kron m n x y) q =
      unpack m x (finProdFinEquiv.symm q).1 *
        unpack n y (finProdFinEquiv.symm q).2 := by
  obtain ⟨⟨j, p⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Equiv.symm_apply_apply]
  exact unpack_kron x y j p

/-- Das Ergebnis passt in m*n Bits, ohne Voraussetzung an x und y. -/
theorem kron_bound (m n x y : ℕ) : kron m n x y < 2 ^ (m*n) := by
  induction m with
  | zero =>
    rw [kron_zero]
    exact Nat.two_pow_pos _
  | succ m ih =>
    rw [kron_succ]
    refine Nat.xor_lt_two_pow ?_ ?_
    · by_cases hb : x.testBit m = true
      · have hi := Nat.mul_le_mul_right (2 ^ (m*n))
          (Nat.mod_lt y (Nat.two_pow_pos n))
        rw [Nat.succ_mul] at hi
        have hp : 2 ^ ((m+1)*n) = 2 ^ n * 2 ^ (m*n) := by
          rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m*n)) (2 ^ n)]
        rw [ite_eq_left hb, hp, Nat.shiftLeft_eq]
        exact lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (Nat.two_pow_pos (m*n))) hi
      · rw [ite_eq_right hb]
        exact Nat.two_pow_pos _
    · have hle : m*n ≤ (m+1)*n := by
        rw [Nat.succ_mul]
        exact Nat.le_add_right _ _
      exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) hle)

end Gruppen2048.Binary.Third.Pairing.Fold
