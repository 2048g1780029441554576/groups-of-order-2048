module

public import Gruppen2048.PcSymbolic

/-! Sämtliche zentralen Erweiterungen mit zusätzlichen Nullvorgaben.
Die Ausgabe zählt an dieser Stelle noch keine Isomorphieklassen. -/

@[expose] public section

namespace Gruppen2048.PC

namespace Tests

def aligned (ps : Tests) : Bool := ps.all fun p => p.1.base == p.2.base

def masks (ps : Tests) : List ℕ :=
  (ps.map (fun p => p.1.mask ^^^ p.2.mask)).filter (· != 0)

def sols (ps : Tests) (n : ℕ) (zeros : List ℕ) : List ℕ :=
  if aligned ps then combos (kernelGens n (masks ps ++ zeros.map (fun i => 2^i))) else []

theorem holds_iff (ps : Tests) (b : ℕ) :
    holds b ps ↔ aligned ps = true ∧ ∀ r ∈ masks ps, parity (r &&& b) = false := by
  simp only [holds, aligned, List.all_eq_true, beq_iff_eq, masks, List.forall_mem_filter,
    List.forall_mem_map, bne_iff_ne]
  constructor
  · intro h
    exact ⟨fun p hp => (h p hp).1,fun p hp _ => (h p hp).2⟩
  · rintro ⟨h,h'⟩ p hp
    refine ⟨h p hp, ?_⟩
    by_cases hz : p.1.mask ^^^ p.2.mask = 0
    · simp [hz]
    · exact h' p hp hz

theorem mem_sols (ps : Tests) (n b : ℕ) (zeros : List ℕ) :
    b ∈ sols ps n zeros ↔ b < 2 ^ n ∧ holds b ps ∧ ∀ i ∈ zeros, b.testBit i = false := by
  rw [sols, holds_iff]
  split
  next h =>
    simp only [kernelGens_iff, List.forall_mem_append, List.forall_mem_map, parity_unit, h, true_and]
  next h => simp [h]

end Tests

def solutions (rs : Code) (zeros : List ℕ := []) : List ℕ :=
  Tests.sols (extTests rs 0) (liftSize rs) zeros

theorem mem_solutions {rs : Code} (hb : Bounded rs) (bits : ℕ) (zeros : List ℕ) :
    bits ∈ solutions rs zeros ↔ bits < 2 ^ liftSize rs ∧
      Realizes (liftCode rs bits) ∧ ∀ i ∈ zeros, bits.testBit i = false := by
  rw [solutions, Tests.mem_sols, extTests_iff hb, Nat.shiftRight_zero,
    ok_iff (liftCode_bounded hb bits)]

/-- Die ungefilterte Liste deckt genau die konsistenten Anhebungen ab. -/
theorem mem_lift_solutions {rs : Code} (hb : Bounded rs) (ss : Code) :
    ss ∈ (solutions rs).map (liftCode rs) ↔ LiftOf rs ss ∧ Realizes ss := by
  rw [List.mem_map]
  constructor
  · rintro ⟨bits, h, rfl⟩
    exact ⟨liftCode_ok _ _, ((mem_solutions hb _ _).mp h).2.1⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨he,hb'⟩ := hl.decode
    exact ⟨_,(mem_solutions hb _ _).mpr ⟨hb', he.symm ▸ hr, by simp⟩,he⟩

end Gruppen2048.PC
