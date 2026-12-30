module

public import Gruppen2048.PcSymbolBase

/-!
# Korrektheit der symbolischen Multiplikation

Der Basisanteil folgt der alten Multiplikation. Bei jeder Belegung der
Masken stimmt die gesamte Rechnung mit dem Produkt im angehobenen Code
überein. Dabei wird nur die Beschränktheit des Codes benutzt.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {rs : Code} {r : Row}

theorem seval_zero_base (f : Sym → Sym → Sym) (xs : List Sym) (a : Sym) (ha : a.base = 0) :
    seval f xs a = ⟨0, a.mask⟩ := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [seval, ha, Nat.zero_testBit, ite_eq_right (by decide : ¬ false = true), ih _ (by simp [Sym.tail, ha])]
    rfl

theorem smul_zero_base_left (rs : Code) (offset : ℕ) (a b : Sym)
    (ha : a.base = 0) (hb : b.base < 2 ^ rs.length) :
    smul rs offset a b = ⟨b.base, a.mask ^^^ b.mask⟩ := by
  cases rs with
  | nil =>
    have : b.base = 0 := by simpa using hb
    rw [smul, this]
  | cons r rs => rw [smul, ite_eq_left ha]

theorem smul_zero_base_right (rs : Code) (offset : ℕ) (a b : Sym)
    (ha : a.base < 2 ^ rs.length) (hb : b.base = 0) :
    smul rs offset a b = ⟨a.base, a.mask ^^^ b.mask⟩ := by
  cases rs with
  | nil =>
    have : a.base = 0 := by simpa using ha
    rw [smul, this]
  | cons r rs =>
    rw [smul, hb]
    split <;> simp_all only [ite_true]

theorem smul_step (r : Row) (rs : Code) (offset : ℕ) (a b : Sym)
    (ha : a.base < 2 ^ (rs.length + 1)) (hb : b.base < 2 ^ (rs.length + 1)) :
    smul (r :: rs) offset a b =
      symStep r offset (smul rs (offset + (rs.length + 1))) a b := by
  rw [smul]
  split
  · next hz =>
    have ht : a.tail.base = 0 := by simp [Sym.tail, hz]
    simp only [symStep, hz, Nat.zero_testBit, Bool.false_eq_true, ite_false, Bool.false_and,
      Bool.false_xor, smul_zero_base_left rs _ a.tail b.tail ht (shr_one_lt hb)]
    simp [Sym.cons, Sym.tail]
  · split
    · next hz =>
      have ht : b.tail.base = 0 := by simp [Sym.tail, hz]
      have he : b.tail = ⟨0, b.mask⟩ := by simp [Sym.tail, hz]
      have hu (f : Sym → Sym → Sym) (xs : List Sym) : seval f xs b.tail = b.tail :=
        (seval_zero_base f xs _ ht).trans he.symm
      simp only [symStep, hz, Nat.zero_testBit, Bool.and_false, Bool.xor_false, hu, ite_self,
        Bool.false_eq_true, ite_false, smul_zero_base_right rs _ a.tail b.tail (shr_one_lt ha) ht]
      simp [Sym.cons, Sym.tail]
    · rfl

private theorem left_identity (rs : Code) (n : ℕ) (hn : n < 2 ^ rs.length) : mul rs 0 n = n := by
  induction rs generalizing n with
  | nil =>
    have : n = 0 := by simpa using hn
    rw [this, mul]
  | cons r rs ih =>
    simp only [mul, Nat.zero_testBit, Bool.false_eq_true, Bool.false_xor, Bool.false_and,
      ite_false, Nat.zero_shiftRight, ih _ (shr_one_lt hn), bit_testBit_shr]

private theorem images_lt {xs : List Sym} {n : ℕ} (h : ∀ x ∈ xs, x.base < 2 ^ n) :
    ∀ x ∈ xs.map Sym.base, x < 2 ^ n := List.forall_mem_map.mpr h

private theorem simages_lt {xs : List ℕ} {n : ℕ} (h : ∀ x ∈ xs, x < 2 ^ n) (offset : ℕ) :
    ∀ x ∈ simages xs offset, x.base < 2 ^ n := by
  intro x hx
  apply h
  rw [← simages_base xs offset]
  exact List.mem_map_of_mem hx

private theorem seval_base_of (hb : Bounded rs) {f : Sym → Sym → Sym}
    (hf : ∀ a b : Sym, a.base < 2 ^ rs.length → b.base < 2 ^ rs.length →
      (f a b).base = mul rs a.base b.base)
    (xs : List Sym) (a : Sym) (hx : ∀ x ∈ xs, x.base < 2 ^ rs.length) :
    (seval f xs a).base = eval (mul rs) (xs.map Sym.base) a.base := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    have hu := ih a.tail hx.2
    rw [seval, List.map_cons, eval]
    split
    · rw [hf _ _ (by rw [hu]; exact hb.eval_lt (images_lt hx.2) _) hx.1, hu]
      rfl
    · exact hu

theorem smul_base (hb : Bounded rs) (offset : ℕ) (a b : Sym)
    (ha : a.base < 2 ^ rs.length) (hb' : b.base < 2 ^ rs.length) :
    (smul rs offset a b).base = mul rs a.base b.base := by
  induction rs generalizing offset a b with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hr, hlen, hs, hi⟩ := hb
    let o := offset + (rs.length + 1)
    let f := smul rs o
    let u := if a.base.testBit 0 then seval f (simages r.images (offset+1)) b.tail else b.tail
    have hu : u.base = if a.base.testBit 0 then eval (mul rs) r.images (b.base >>> 1)
        else b.base >>> 1 := by
      unfold u
      split
      · rw [seval_base_of hr (ih hr o) _ _ (simages_lt hi _), simages_base]
        rfl
      · rfl
    have hut : u.base < 2 ^ rs.length := by
      rw [hu]
      exact ite_lt_bound (hr.eval_lt hi _) (shr_one_lt hb')
    have hv := ih hr o a.tail u (shr_one_lt ha) hut
    have hvt : (f a.tail u).base < 2 ^ rs.length := by
      rw [show (f a.tail u).base = _ from hv]
      exact hr.mul_lt (shr_one_lt ha) hut
    rw [smul_step _ _ _ _ _ ha hb', mul]
    dsimp only [symStep, Sym.cons]
    change Nat.bit _ (if a.base.testBit 0 && b.base.testBit 0 then
      f (f a.tail u) ⟨r.sq, 2 ^ offset⟩ else f a.tail u).base = _
    split
    · rw [ih hr o _ _ hvt hs, hv, hu]
      rfl
    · rw [hv, hu]
      rfl

theorem smul_lt (hb : Bounded rs) (offset : ℕ) (a b : Sym)
    (ha : a.base < 2 ^ rs.length) (hb' : b.base < 2 ^ rs.length) :
    (smul rs offset a b).base < 2 ^ rs.length := by
  rw [smul_base hb offset a b ha hb']
  exact hb.mul_lt ha hb'

theorem seval_base (hb : Bounded rs) (offset : ℕ) (xs : List Sym) (a : Sym)
    (hx : ∀ x ∈ xs, x.base < 2 ^ rs.length) :
    (seval (smul rs offset) xs a).base = eval (mul rs) (xs.map Sym.base) a.base :=
  seval_base_of hb (smul_base hb offset) xs a hx

theorem seval_lt (hb : Bounded rs) (offset : ℕ) (xs : List Sym) (a : Sym)
    (hx : ∀ x ∈ xs, x.base < 2 ^ rs.length) :
    (seval (smul rs offset) xs a).base < 2 ^ rs.length := by
  rw [seval_base hb offset xs a hx]
  exact hb.eval_lt (images_lt hx) _

/-- Die Auswertung hat implizit die zusätzliche zentrale Spalte. -/
private theorem seval_value_of (hb : Bounded rs) (offset bits : ℕ)
    (hf : ∀ a b : Sym, a.base < 2 ^ rs.length → b.base < 2 ^ rs.length →
      (smul rs offset a b).value rs.length bits =
        mul (liftCode rs (bits >>> offset)) (a.value rs.length bits) (b.value rs.length bits))
    (xs : List Sym) (a : Sym) (hx : ∀ x ∈ xs, x.base < 2 ^ rs.length)
    (ha : a.base < 2 ^ xs.length) :
    (seval (smul rs offset) xs a).value rs.length bits =
      eval (mul (liftCode rs (bits >>> offset)))
        (xs.map (fun x => x.value rs.length bits) ++ [2 ^ rs.length]) (a.value xs.length bits) := by
  induction xs generalizing a with
  | nil =>
    have ha0 : a.base = 0 := by simpa using ha
    have hl : 2 ^ rs.length < 2 ^ (liftCode rs (bits >>> offset)).length := by
      rw [liftCode_length]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    simp only [seval, List.map_nil, List.nil_append, List.length_nil, Sym.value, ha0,
      pow_zero, Nat.one_mul, Nat.zero_add, eval, left_identity _ _ hl]
    cases parity (a.mask &&& bits) <;> simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    have hi := ih a.tail hx.2 (shr_one_lt ha)
    rw [seval, List.map_cons, List.cons_append, List.length_cons, eval, Sym.value_first, Sym.value_tail]
    split
    · rw [hf _ _ (seval_lt hb _ _ _ hx.2) hx.1, hi]
    · exact hi

theorem smul_value (hb : Bounded rs) (offset bits : ℕ) (a b : Sym)
    (ha : a.base < 2 ^ rs.length) (hb' : b.base < 2 ^ rs.length) :
    (smul rs offset a b).value rs.length bits =
      mul (liftCode rs (bits >>> offset)) (a.value rs.length bits) (b.value rs.length bits) := by
  induction rs generalizing offset a b with
  | nil =>
    have ha0 : a.base = 0 := by simpa using ha
    have hb0 : b.base = 0 := by simpa using hb'
    simp only [smul, Sym.value, liftCode, List.length_nil, parity_mask_xor, pow_zero,
      Nat.one_mul, Nat.zero_add, ha0, hb0]
    cases parity (a.mask &&& bits) <;> cases parity (b.mask &&& bits) <;> rfl
  | cons r rs ih =>
    obtain ⟨hr, hlen, hs, hi⟩ := hb
    let o := offset + (rs.length + 1)
    let f := smul rs o
    let u := if a.base.testBit 0 then seval f (simages r.images (offset+1)) b.tail else b.tail
    let t := mul (liftCode rs (bits >>> o))
    have hu : u.value rs.length bits =
        if a.base.testBit 0 then eval t (Extension.putImages rs.length r.images (bits >>> offset >>> 1))
          (b.tail.value rs.length bits) else b.tail.value rs.length bits := by
      unfold u
      split
      · have hb2 : b.tail.base < 2 ^ (simages r.images (offset+1)).length := by
          rw [simages_length, hlen]
          exact shr_one_lt hb'
        rw [seval_value_of hr o bits (ih hr o) _ _ (simages_lt hi _) hb2,
          simages_value, simages_length, hlen, Nat.shiftRight_add bits offset 1]
      · rfl
    have hut : u.base < 2 ^ rs.length := by
      unfold u
      split
      · exact seval_lt hr o _ _ (simages_lt hi _)
      · exact shr_one_lt hb'
    have hvt := smul_lt hr o a.tail u (shr_one_lt ha) hut
    have hv := ih hr o a.tail u (shr_one_lt ha) hut
    rw [smul_step _ _ _ _ _ ha hb', liftCode, mul]
    dsimp only [symStep, Extension.putRow, List.length_cons]
    simp only [Sym.value_cons, Sym.value_first, Sym.value_tail]
    rw [hlen, ← Nat.shiftRight_add bits offset (rs.length + 1)]
    change Nat.bit _ ((if a.base.testBit 0 && b.base.testBit 0 then
      f (f a.tail u) ⟨r.sq, 2 ^ offset⟩ else f a.tail u).value rs.length bits) = _
    split
    · rw [ih hr o _ _ hvt hs, hv, hu, Sym.value_unit]
    · rw [hv, hu]

theorem seval_value (hb : Bounded rs) (offset bits : ℕ) (xs : List Sym) (a : Sym)
    (hx : ∀ x ∈ xs, x.base < 2 ^ rs.length) (ha : a.base < 2 ^ xs.length) :
    (seval (smul rs offset) xs a).value rs.length bits =
      eval (mul (liftCode rs (bits >>> offset)))
        (xs.map (fun x => x.value rs.length bits) ++ [2 ^ rs.length]) (a.value xs.length bits) :=
  seval_value_of hb offset bits (smul_value hb offset bits) xs a hx ha

end Gruppen2048.PC
