module

public import Gruppen2048.PcSpaceLiftBits

/-!
# Zusammengesetzte Spalten in Bitdarstellung

Zwei Bitblöcke werden durch Verschieben und XOR aneinandergehängt. Passt der
untere Block in seine n Stellen, so entspricht das Zusammensetzen der Zahlen
genau dem Aneinanderhängen der zugehörigen Vektoren. Dasselbe gilt für die
drei Blöcke einer Spalte des Gleichungssystems.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-! ## Größenschranke -/

/-- Passen beide Blöcke in ihre Stellen, so passt auch die zusammengesetzte Zahl. -/
theorem joinBits_lt {n m a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ m) :
    joinBits n a b < 2 ^ (n + m) := by
  have h1 : a < 2 ^ (n + m) :=
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n m))
  have h2 : b <<< n < 2 ^ (n + m) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ n) (2 ^ m)]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos n)
  unfold joinBits
  exact Nat.xor_lt_two_pow h1 h2

/-! ## Bits der zusammengesetzten Zahl -/

/-- Unterhalb der Stelle n liest man den unteren Block. -/
theorem joinBits_testBit_low {n a b i : ℕ} (hi : i < n) :
    (joinBits n a b).testBit i = a.testBit i := by
  have hn : ¬ n ≤ i := Nat.not_le.mpr hi
  unfold joinBits
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  simp [hn]

/-- Ab der Stelle n liest man den oberen Block. -/
theorem joinBits_testBit_high {n a b : ℕ} (ha : a < 2 ^ n) (j : ℕ) :
    (joinBits n a b).testBit (n + j) = b.testBit j := by
  have h1 : a.testBit (n + j) = false :=
    Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n j)))
  unfold joinBits
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, h1]
  simp

/-! ## Koordinaten der zusammengesetzten Vektoren -/

/-- Die vorderen Koordinaten stammen aus dem ersten Vektor. -/
theorem joinVec_left {n m : ℕ} (a : Vec n) (b : Vec m) (i : Fin n) :
    joinVec a b (Fin.castAdd m i) = a i :=
  Fin.append_left a b i

/-- Die hinteren Koordinaten stammen aus dem zweiten Vektor. -/
theorem joinVec_right {n m : ℕ} (a : Vec n) (b : Vec m) (j : Fin m) :
    joinVec a b (Fin.natAdd n j) = b j :=
  Fin.append_right a b j

/-- Gleiche Bits liefern gleiche Koordinaten, auch bei verschiedenen Längen. -/
theorem unpack_apply_of_testBit_eq {n m x y : ℕ} (i : Fin n) (j : Fin m)
    (h : x.testBit i.val = y.testBit j.val) : unpack n x i = unpack m y j := by
  simp only [unpack, h]

/-! ## Entpacken -/

/-- Das Entpacken überführt das Zusammensetzen der Zahlen in das der Vektoren. -/
theorem unpack_joinBits {n m a b : ℕ} (ha : a < 2 ^ n) :
    unpack (n + m) (joinBits n a b) = joinVec (unpack n a) (unpack m b) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · -- Koordinaten des unteren Blocks
    change unpack (n + m) (joinBits n a b) (Fin.castAdd m k) =
      joinVec (unpack n a) (unpack m b) (Fin.castAdd m k)
    rw [joinVec_left]
    exact unpack_apply_of_testBit_eq _ _ (joinBits_testBit_low k.isLt)
  · -- Koordinaten des oberen Blocks
    change unpack (n + m) (joinBits n a b) (Fin.natAdd n j) =
      joinVec (unpack n a) (unpack m b) (Fin.natAdd n j)
    rw [joinVec_right]
    exact unpack_apply_of_testBit_eq _ _ (joinBits_testBit_high ha j.val)

/-! ## Drei Blöcke -/

/-- Drei Blöcke mit je n Stellen passen zusammen in 3n Stellen. -/
theorem threeBits_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i : Fin 3, f i.val < 2 ^ n) :
    threeBits n f < 2 ^ (n + (n + n)) := by
  have h0 : f 0 < 2 ^ n := h ⟨0, by decide⟩
  have h1 : f 1 < 2 ^ n := h ⟨1, by decide⟩
  have h2 : f 2 < 2 ^ n := h ⟨2, by decide⟩
  unfold threeBits
  exact joinBits_lt h0 (joinBits_lt h1 h2)

/-- Das Entpacken dreier Blöcke liefert die drei aneinandergehängten Vektoren. -/
theorem unpack_threeBits {n : ℕ} {f : ℕ → ℕ} (h : ∀ i : Fin 3, f i.val < 2 ^ n) :
    unpack (n + (n + n)) (threeBits n f) =
      joinVec (unpack n (f 0)) (joinVec (unpack n (f 1)) (unpack n (f 2))) := by
  have h0 : f 0 < 2 ^ n := h ⟨0, by decide⟩
  have h1 : f 1 < 2 ^ n := h ⟨1, by decide⟩
  unfold threeBits
  rw [unpack_joinBits h0, unpack_joinBits h1]

end Gruppen2048.Binary.Space
