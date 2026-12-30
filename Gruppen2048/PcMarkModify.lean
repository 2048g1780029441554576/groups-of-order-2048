module

public import Gruppen2048.PcEnumeration

/-!
# Abänderung der Erzeuger um den zentralen Kern als Liste von Bitwörtern

Die Abänderung `modify ys z c` multipliziert den i-ten Erzeuger genau dann
mit dem zentralen Element z, wenn das i-te Bit von c gesetzt ist. Hier wird
sie durch Normalwörter über der Folge `ys ++ [z]` ausgedrückt. Verschwindet
die Korrektur `delta rs c`, so erfüllen die neuen Erzeuger dieselbe
Präsentation.

Die benötigten Auswertungen einzelner Bitwörter werden direkt aus der
Definition von `word` bewiesen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Bitwörter der abgeänderten Erzeuger. Der letzte Eintrag ist der
zentrale Erzeuger selbst. -/
def kernelMove (n c : ℕ) : List ℕ :=
  ((List.range n).map fun i => if c.testBit i then 2^i + 2^n else 2^i) ++ [2^n]

variable {G : Type} [Group G]

/-! ### Einträge der abgeänderten Folge -/

/-- Der i-te Eintrag der abgeänderten Folge. -/
theorem getElem_modify (ys : List G) (z : G) (c i : ℕ)
    (hi : i < (modify ys z c).length) :
    (modify ys z c)[i] =
      z ^ (c.testBit i).toNat * ys[i]'(by rwa [modify_length] at hi) := by
  induction ys generalizing c i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hb : (c >>> 1).testBit i = c.testBit (i + 1) := by
        rw [Nat.testBit_shiftRight, Nat.add_comm]
      have h := ih (c >>> 1) i (by simpa using hi)
      rw [hb] at h
      exact h

/-! ### Die Bitwörter beschreiben die Abänderung -/

/-- Die Auswertung der Bitwörter ergibt genau die abgeänderte Folge. -/
theorem kernelMove_eq {G : Type} [Group G] (ys : List G) (z : G) (c : ℕ) :
    (kernelMove ys.length c).map (word (ys ++ [z])) = modify ys z c ++ [z] := by
  have h1 : ((List.range ys.length).map fun i =>
      word (ys ++ [z]) (if c.testBit i then 2 ^ i + 2 ^ ys.length else 2 ^ i)) =
        modify ys z c := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < ys.length := by simpa using h₁
      simp only [List.getElem_map, List.getElem_range, getElem_modify]
      cases h : c.testBit i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, pow_zero, one_mul]
        exact (Extension.append_word ys z _ (Nat.pow_lt_pow_right (by decide) hi)).1.trans
          (word_single ys i hi)
      | true =>
        simp only [↓reduceIte, Bool.toNat_true, pow_one]
        rw [(Extension.append_word ys z (2 ^ i) (Nat.pow_lt_pow_right (by decide) hi)).2,
          word_single ys i hi]
  rw [kernelMove, List.map_append, List.map_map, List.map_singleton, Extension.append_last]
  exact congrArg (fun l => l ++ [z]) h1

/-! ### Erhaltung der Präsentation -/

/-- Verschwindet die Korrektur der Relationsbits, so erfüllen die durch
`kernelMove` beschriebenen Erzeuger dieselbe Präsentation. -/
theorem kernelMoves_present {G : Type} [Group G] {ys : List G} {z : G} {rs : Code} {b : ℕ}
    (hp : Presents (liftCode rs b) (ys ++ [z])) (hb : Bounded rs)
    (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1)
    (c : ℕ) (hd : delta rs c = 0) :
    Presents (liftCode rs b) ((kernelMove rs.length c).map (word (ys ++ [z]))) := by
  have hl : ys.length = rs.length := by
    have h := hp.rels.length
    rw [liftCode_length, List.length_append, List.length_singleton] at h
    omega
  have h := hp.modify hb hc hz c
  rw [hd, Nat.xor_zero] at h
  rw [← hl, kernelMove_eq]
  exact h

end Gruppen2048.PC
