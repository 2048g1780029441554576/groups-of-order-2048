module

public import Gruppen2048.PcExtendBits
public import Gruppen2048.PcMarkWords

/-!
# Bittest für angehobene Bilderlisten

Der Eintrag an der Stelle `i` von `putImages n as b` hängt nur vom Bit `i` der
Eingabe `b` ab. Daraus folgt: Die angehobene identische Bilderliste ist genau
dann wieder die identische Liste, wenn alle verbrauchten Bits verschwinden.
Für ganze Zeilen kommt das Quadratbit an der Stelle null hinzu.
-/

@[expose] public section

namespace Gruppen2048.PC

open Extension Mark

/-! ## Zugriff auf Listeneinträge -/

/-- Der vorderste Eintrag einer nichtleeren Liste. -/
theorem bang_cons_zero (x : ℕ) (l : List ℕ) : (x :: l)[0]! = x := by
  first
    | rfl
    | simp

/-- Ein späterer Eintrag einer nichtleeren Liste liegt im Rest. -/
theorem bang_cons_succ (x : ℕ) (l : List ℕ) (i : ℕ) :
    (x :: l)[i + 1]! = l[i]! := by
  first
    | rfl
    | simp

/-! ## Einzelne Wörter -/

/-- Bei verschwindendem niedrigsten Bit bleibt das Wort unverändert. -/
theorem putWord_of_false {n a b : ℕ} (h : b.testBit 0 = false) :
    putWord n a b = a := by
  unfold putWord
  exact if_neg (fun h' => Bool.false_ne_true (h.symm.trans h'))

/-- Bei gesetztem niedrigsten Bit kommt der neue Erzeuger hinzu. -/
theorem putWord_of_true {n a b : ℕ} (h : b.testBit 0 = true) :
    putWord n a b = a + 2 ^ n := by
  unfold putWord
  exact if_pos h

/-- Das Wort bleibt genau dann unverändert, wenn das niedrigste Bit
verschwindet. -/
theorem putWord_eq_self {n a b : ℕ} :
    putWord n a b = a ↔ b.testBit 0 = false := by
  constructor
  · intro h
    cases hb : b.testBit 0 with
    | false => rfl
    | true =>
      rw [putWord_of_true hb] at h
      have hp : 0 < 2 ^ n := Nat.two_pow_pos n
      exact absurd h (by omega)
  · exact putWord_of_false

/-- Das niedrigste Bit nach einer Verschiebung um `i` ist das Bit `i`. -/
theorem testBit_shift_zero (b i : ℕ) : (b >>> i).testBit 0 = b.testBit i := by
  rw [Nat.testBit_shiftRight, Nat.add_zero]

/-! ## Länge und Einträge der angehobenen Liste -/

/-- Beim Anheben wächst die Bilderliste um genau einen Eintrag. -/
theorem length_putImages (n : ℕ) (as : List ℕ) (b : ℕ) :
    (putImages n as b).length = as.length + 1 := by
  induction as generalizing b with
  | nil => rfl
  | cons a as ih =>
    rw [putImages, List.length_cons, ih, List.length_cons]

/-- Der Eintrag an der Stelle `i` wird allein durch das Bit `i` bestimmt. -/
theorem putImages_index {n : ℕ} {as : List ℕ} {i : ℕ} (hi : i < as.length) (b : ℕ) :
    (putImages n as b)[i]! = putWord n as[i]! (b >>> i) := by
  have key : ∀ (as : List ℕ) (i b : ℕ), i < as.length →
      (putImages n as b)[i]! = putWord n as[i]! (b >>> i) := by
    intro as
    induction as with
    | nil =>
      intro i b hi
      exact absurd hi (Nat.not_lt_zero i)
    | cons a as ih =>
      intro i b hi
      cases i with
      | zero =>
        rw [putImages, bang_cons_zero, bang_cons_zero, Nat.shiftRight_zero]
      | succ i =>
        have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
        rw [putImages, bang_cons_succ, bang_cons_succ, ih i (b >>> 1) hi',
          ← Nat.shiftRight_add, Nat.add_comm 1 i]
  exact key as i b hi

/-- Der letzte Eintrag ist immer der neue zentrale Erzeuger. -/
theorem putImages_last (n : ℕ) (as : List ℕ) (b : ℕ) :
    (putImages n as b)[as.length]! = 2 ^ n := by
  induction as generalizing b with
  | nil => exact bang_cons_zero (2 ^ n) []
  | cons a as ih =>
    exact (bang_cons_succ (putWord n a b) (putImages n as (b >>> 1)) as.length).trans
      (ih (b >>> 1))

/-! ## Die identische Bilderliste -/

/-- Die identische Bilderliste auf `n` Erzeugern hat die Länge `n`. -/
theorem length_ident (n : ℕ) : (ident n).length = n := by
  simp [ident]

/-- Der Eintrag `i` der identischen Bilderliste ist der Erzeuger `i`. -/
theorem ident_index {n i : ℕ} (hi : i < n) : (ident n)[i]! = 2 ^ i := by
  have hl : i < (ident n).length := by
    rw [length_ident]
    exact hi
  rw [getElem!_pos (ident n) i hl]
  simp [ident]

/-- Die angehobene identische Liste ist genau dann identisch, wenn die
ersten `n` Bits der Eingabe verschwinden. -/
theorem putImages_ident (n b : ℕ) :
    putImages n (ident n) b = ident (n+1) ↔ ∀ i < n, b.testBit i = false := by
  have entry : ∀ i < n,
      (putImages n (ident n) b)[i]! = putWord n (2 ^ i) (b >>> i) := by
    intro i hi
    have hl : i < (ident n).length := by
      rw [length_ident]
      exact hi
    rw [putImages_index hl, ident_index hi]
  constructor
  · intro h i hi
    have hi' : i < n + 1 := by omega
    have he := entry i hi
    rw [h, ident_index hi'] at he
    have hz := putWord_eq_self.mp he.symm
    rw [testBit_shift_zero] at hz
    exact hz
  · intro h
    apply List.ext_getElem
    · rw [length_putImages, length_ident, length_ident]
    · intro i h1 h2
      have hi : i < n + 1 := by
        rw [length_ident] at h2
        exact h2
      have e1 := getElem!_pos (putImages n (ident n) b) i h1
      have e2 := getElem!_pos (ident (n+1)) i h2
      refine e1.symm.trans (Eq.trans ?_ e2)
      rw [ident_index hi]
      by_cases hin : i < n
      · -- Alte Einträge bleiben wegen des verschwindenden Bits erhalten.
        rw [entry i hin]
        exact putWord_eq_self.mpr (by rw [testBit_shift_zero]; exact h i hin)
      · -- Der letzte Eintrag ist unabhängig von der Eingabe.
        have hin' : i = n := by omega
        have hlast := putImages_last n (ident n) b
        rw [length_ident] at hlast
        rw [hin']
        exact hlast

/-! ## Ganze Zeilen -/

/-- Eine angehobene triviale Zeile ist genau dann trivial, wenn das Quadratbit
und alle `n` Bildbits verschwinden. -/
theorem putRow_ident (n b : ℕ) :
    (putRow n ⟨0,ident n⟩ b).sq = 0 ∧ (putRow n ⟨0,ident n⟩ b).images = ident (n+1) ↔
      ∀ i < n+1, b.testBit i = false := by
  have hs : (putRow n ⟨0, ident n⟩ b).sq = putWord n 0 b := rfl
  have him : (putRow n ⟨0, ident n⟩ b).images =
      putImages n (ident n) (b >>> 1) := rfl
  rw [hs, him, putWord_eq_self, putImages_ident]
  constructor
  · intro ⟨h0, hr⟩ i hlt
    cases i with
    | zero => exact h0
    | succ j =>
      have h := hr j (by omega)
      rw [Nat.testBit_shiftRight, Nat.add_comm 1 j] at h
      exact h
  · intro h
    refine ⟨h 0 (by omega), fun j hj => ?_⟩
    rw [Nat.testBit_shiftRight, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

end Gruppen2048.PC
