module

public import Gruppen2048.PcLayerReady
public import Gruppen2048.PcEquations

/-!
# Symbolische Zentralitätstests für die letzte Schicht

Wächst nach dem Heben keine neue Schicht, so haben alle Hebungen der
letzten k Erzeuger Quadrat eins und vertauschen mit allen Erzeugern.
Wir schreiben diese Bedingungen als symbolische Gleichungen, also als
Kontrolle im Elterncode und lineare Gleichungen für die Kozyklenbits.
Die Gleichungen sind notwendig dafür, dass keine Schicht wächst.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Quadrat eins und Vertauschbarkeit des i-ten Erzeugers, symbolisch. -/
def centralTest (rs : Code) (i : ℕ) : Tests :=
  (smul rs 0 ⟨2 ^ i, 0⟩ ⟨2 ^ i, 0⟩, ⟨0, 0⟩) ::
    (List.range rs.length).map (fun j =>
      (smul rs 0 ⟨2 ^ j, 0⟩ ⟨2 ^ i, 0⟩, smul rs 0 ⟨2 ^ i, 0⟩ ⟨2 ^ j, 0⟩))

/-- Die Tests für alle k Erzeuger der letzten Schicht. -/
def centralTests (rs : Code) (n k : ℕ) : Tests :=
  (List.range k).flatMap (fun j => centralTest rs (n + j))

/-- Ein Symbol mit leerer Maske hat bei jeder Belegung seinen Basiswert. -/
theorem symValue_of_zero_mask (x n bits : ℕ) :
    (⟨x, 0⟩ : Sym).value n bits = x := by
  have h : parity (((0 : ℕ) ^^^ 0) &&& bits) = false :=
    ((Tests.pair_iff (a := ⟨0, 0⟩) (b := ⟨0, 0⟩) (n := 0)
      (Nat.two_pow_pos 0) (Nat.two_pow_pos 0) bits).mpr rfl).2
  rw [Nat.xor_self, Nat.zero_and] at h
  simp [Sym.value, h]

/-- Das symbolische Produkt maskenfreier Wörter ist das Produkt im gehobenen Code. -/
theorem smul_value_of_zero_mask {rs : Code} (hb : Bounded rs) {x y : ℕ}
    (hx : x < 2 ^ rs.length) (hy : y < 2 ^ rs.length) (a : ℕ) :
    (smul rs 0 ⟨x, 0⟩ ⟨y, 0⟩).value rs.length a = mul (liftCode rs a) x y := by
  have h := smul_value hb 0 a ⟨x, 0⟩ ⟨y, 0⟩ hx hy
  have hvx := symValue_of_zero_mask x rs.length a
  have hvy := symValue_of_zero_mask y rs.length a
  rw [Nat.shiftRight_zero] at h
  exact h.trans (congrArg₂ (mul (liftCode rs a)) hvx hvy)

/-- Ist die Hebung des i-ten Erzeugers zentral mit Quadrat eins, so gelten seine Tests. -/
theorem centralTest_of_terminal {rs : Code} {i a : ℕ} (hb : Bounded rs)
    (hi : i < rs.length) (ht : terminal (liftCode rs a) i = true) :
    Tests.holds a (centralTest rs i) := by
  have hg : 2 ^ i < 2 ^ rs.length := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  have hpos : 0 < 2 ^ rs.length := Nat.two_pow_pos _
  rw [terminal, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
  obtain ⟨hs, hc⟩ := ht
  unfold Tests.holds centralTest
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · -- Die Quadratgleichung.
    refine (Tests.pair_iff (a := smul rs 0 ⟨2 ^ i, 0⟩ ⟨2 ^ i, 0⟩) (b := ⟨0, 0⟩)
      (n := rs.length) (smul_lt hb 0 _ _ hg hg) hpos a).mpr ?_
    exact (smul_value_of_zero_mask hb hg hg a).trans
      (hs.trans (symValue_of_zero_mask 0 rs.length a).symm)
  · -- Die Vertauschungsgleichungen.
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hjl : j < rs.length := List.mem_range.mp hj
    have hh : 2 ^ j < 2 ^ rs.length := Nat.pow_lt_pow_right (by decide : 1 < 2) hjl
    have hjm : j < (liftCode rs a).length := by
      rw [liftCode_length]
      exact Nat.lt_succ_of_lt hjl
    have he : mul (liftCode rs a) (2 ^ j) (2 ^ i) = mul (liftCode rs a) (2 ^ i) (2 ^ j) :=
      beq_iff_eq.mp (hc j (List.mem_range.mpr hjm))
    refine (Tests.pair_iff (a := smul rs 0 ⟨2 ^ j, 0⟩ ⟨2 ^ i, 0⟩)
      (b := smul rs 0 ⟨2 ^ i, 0⟩ ⟨2 ^ j, 0⟩) (n := rs.length)
      (smul_lt hb 0 _ _ hh hg) (smul_lt hb 0 _ _ hg hh) a).mpr ?_
    exact (smul_value_of_zero_mask hb hh hg a).trans
      (he.trans (smul_value_of_zero_mask hb hg hh a).symm)

/-- Ohne Wachstum bestehen alle k Hebungen den Test auf Zentralität und Quadrat eins. -/
theorem terminal_of_growsLayer_eq_false {rs : Code} {n k a j : ℕ}
    (ht : growsLayer n k rs a = false) (hj : j < k) :
    terminal (liftCode rs a) (n + j) = true := by
  have hall : ((List.range k).all fun j => terminal (liftCode rs a) (n + j)) = true := by
    cases h : ((List.range k).all fun j => terminal (liftCode rs a) (n + j)) with
    | true => rfl
    | false =>
      rw [growsLayer, h] at ht
      exact absurd ht (by decide)
  exact List.all_eq_true.mp hall j (List.mem_range.mpr hj)

/-- Notwendige symbolische Bedingung dafür, dass keine neue Schicht wächst. -/
theorem centralTests_of_no_growth {rs : Code} {n k a : ℕ} (hb : Bounded rs)
    (hl : rs.length = n + k) (ht : growsLayer n k rs a = false) :
    Tests.holds a (centralTests rs n k) := by
  unfold Tests.holds centralTests
  intro p hp
  obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp hp
  have hjk : j < k := List.mem_range.mp hj
  have hi : n + j < rs.length := by omega
  have h := centralTest_of_terminal hb hi (terminal_of_growsLayer_eq_false ht hjk)
  unfold Tests.holds at h
  exact h p hpj

/-- Kontraposition: Verletzt eine Belegung die Tests, so wächst eine neue Schicht. -/
theorem growsLayer_of_not_centralTests {rs : Code} {n k a : ℕ} (hb : Bounded rs)
    (hl : rs.length = n + k) (ht : ¬ Tests.holds a (centralTests rs n k)) :
    growsLayer n k rs a = true := by
  cases h : growsLayer n k rs a with
  | true => rfl
  | false => exact absurd (centralTests_of_no_growth hb hl h) ht

end Gruppen2048.PC
