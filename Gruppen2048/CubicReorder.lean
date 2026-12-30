module

public import Gruppen2048.CubicBase

/-! Umordnung kubischer Atome. Jedes Atom `x i * y j * z k` ist modulo
Korändern äquivalent zu einem Atom mit schwach aufsteigenden Indizes.
Benachbarte Indizes werden durch explizite Koketten vertauscht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Der Grundkörper hat Charakteristik zwei. -/
theorem reorder_char_two : (1 + 1 : F) = 0 := by decide

/-- Skalare Identität für die Vertauschung der ersten beiden Indizes.
Dabei stehen `p, q` für `x i, x j`, `r, s, t` für `y i, y j, y k`
und `u` für `z k`. -/
theorem swap_left_scalar (p q r s t u : F) :
    p * q * t + (p + r) * (q + s) * u + p * q * (t + u) + r * s * u
      = p * s * u + q * r * u := by
  calc
    p * q * t + (p + r) * (q + s) * u + p * q * (t + u) + r * s * u
        = (p * s * u + q * r * u)
          + (1 + 1) * (p * q * t + p * q * u + r * s * u) := by ring
    _ = p * s * u + q * r * u := by
      rw [reorder_char_two, zero_mul, add_zero]

/-- Skalare Identität für die Vertauschung der letzten beiden Indizes.
Dabei steht `p` für `x i`, `q, r, s` für `y i, y j, y k`
und `t, u` für `z j, z k`. -/
theorem swap_right_scalar (p q r s t u : F) :
    p * r * s + (p + q) * t * u + p * (r + t) * (s + u) + q * t * u
      = p * r * u + p * s * t := by
  calc
    p * r * s + (p + q) * t * u + p * (r + t) * (s + u) + q * t * u
        = (p * r * u + p * s * t)
          + (1 + 1) * (p * r * s + p * t * u + q * t * u) := by ring
    _ = p * r * u + p * s * t := by
      rw [reorder_char_two, zero_mul, add_zero]

/-- Die ersten beiden Indizes eines Atoms dürfen vertauscht werden.
Die zugehörige Kokette ist `(x i * x j * y k) • a`. -/
theorem atom_swap_left (i j k : Fin d) (a : Vec h) :
    Equivalent (atom i j k a) (atom j i k a) := by
  change ∃ c : Cochain d h, delta c = atom i j k a + atom j i k a
  refine ⟨fun x y => (x i * x j * y k) • a, ?_⟩
  funext x y z
  change (x i * x j * y k) • a + ((x i + y i) * (x j + y j) * z k) • a
      + (x i * x j * (y k + z k)) • a + (y i * y j * z k) • a
    = (x i * y j * z k) • a + (x j * y i * z k) • a
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul,
    swap_left_scalar (x i) (x j) (y i) (y j) (y k) (z k)]

/-- Die letzten beiden Indizes eines Atoms dürfen vertauscht werden.
Die zugehörige Kokette ist `(x i * y j * y k) • a`. -/
theorem atom_swap_right (i j k : Fin d) (a : Vec h) :
    Equivalent (atom i j k a) (atom i k j a) := by
  change ∃ c : Cochain d h, delta c = atom i j k a + atom i k j a
  refine ⟨fun x y => (x i * y j * y k) • a, ?_⟩
  funext x y z
  change (x i * y j * y k) • a + ((x i + y i) * z j * z k) • a
      + (x i * (y j + z j) * (y k + z k)) • a + (y i * z j * z k) • a
    = (x i * y j * z k) • a + (x i * y k * z j) • a
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul,
    swap_right_scalar (x i) (y i) (y j) (y k) (z j) (z k)]

/-- Jedes Atom ist äquivalent zu einem Atom mit schwach aufsteigenden
Indizes. Der Beweis unterscheidet die sechs möglichen Anordnungen. -/
theorem sort_atom (i j k : Fin d) (a : Vec h) :
    ∃ i' j' k' : Fin d, i' ≤ j' ∧ j' ≤ k' ∧
      Equivalent (atom i j k a) (atom i' j' k' a) := by
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · -- Fall i ≤ j ≤ k: nichts zu tun
      exact ⟨i, j, k, hij, hjk, Equivalent.refl _⟩
    · rcases le_total i k with hik | hki
      · -- Fall i ≤ k ≤ j
        exact ⟨i, k, j, hik, hkj, atom_swap_right i j k a⟩
      · -- Fall k ≤ i ≤ j
        exact ⟨k, i, j, hki, hij,
          Equivalent.trans (atom_swap_right i j k a) (atom_swap_left i k j a)⟩
  · rcases le_total i k with hik | hki
    · -- Fall j ≤ i ≤ k
      exact ⟨j, i, k, hji, hik, atom_swap_left i j k a⟩
    · rcases le_total j k with hjk | hkj
      · -- Fall j ≤ k ≤ i
        exact ⟨j, k, i, hjk, hki,
          Equivalent.trans (atom_swap_left i j k a) (atom_swap_right j i k a)⟩
      · -- Fall k ≤ j ≤ i
        exact ⟨k, j, i, hkj, hji,
          Equivalent.trans
            (Equivalent.trans (atom_swap_left i j k a) (atom_swap_right j i k a))
            (atom_swap_left j k i a)⟩

end Gruppen2048.Binary.Third
