module

public import Gruppen2048.PcTerminal
public import Gruppen2048.PcCheck

/-!
# Schneller Test für die Verlängerung einer eindimensionalen Schicht

Die letzte Stelle jeder Zeile betrifft genau den letzten Erzeuger der
Elternpräsentation. Ist dieser zentral und hat Quadrat eins, muss man nur
diese Stellen prüfen. Eine einzige Maske ersetzt alle Wortprodukte.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Pro Zeile das letzte Bildbit, in der letzten Zeile das Quadratbit. -/
def growthMask : Code → ℕ
  | [] => 0
  | r :: rs => 2 ^ r.images.length ||| (growthMask rs <<< (r.images.length + 1))

def growsFast (rs : Code) (bits : ℕ) : Bool :=
  bits &&& growthMask rs != 0

namespace Growth

private theorem and_shift_zero (a b k : ℕ) :
    a &&& (b <<< k) = 0 ↔ (a >>> k) &&& b = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hh := congrArg (fun x : ℕ => x.testBit (k + i)) h
    simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : k ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      have hh := congrArg (fun x : ℕ => x.testBit j) h
      simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] using hh
    · simp [Nat.testBit_and, Nat.testBit_shiftLeft, hi]

theorem mask_step (bits : ℕ) (r : Row) (rs : Code) :
    bits &&& growthMask (r :: rs) = 0 ↔ bits.testBit r.images.length = false ∧
      (bits >>> (r.images.length + 1)) &&& growthMask rs = 0 := by
  rw [growthMask, Nat.and_or_distrib_left, Nat.or_eq_zero_iff, and_shift_zero,
    Nat.and_two_pow]
  cases bits.testBit r.images.length <;> simp

open Extension

variable {G H : Type} [Group G] [Group H] {r : Row} {rs : Code}
  {xs : List H} {y : H} {ys : List G} {u z : G} {bits : ℕ}

private theorem put_last (n : ℕ) (as : List ℕ) (a bits : ℕ) :
    ∃ bs : List ℕ, putImages n (as ++ [a]) bits =
      bs ++ [putWord n a (bits >>> as.length), 2 ^ n] := by
  induction as generalizing bits with
  | nil => exact ⟨[], by simp [putImages]⟩
  | cons b as ih =>
    obtain ⟨bs, hh⟩ := ih (bits >>> 1)
    exact ⟨putWord n b bits :: bs, by
      rw [List.cons_append, putImages, hh, List.length_cons, Nat.add_comm as.length,
        Nat.shiftRight_add, List.cons_append]⟩

private theorem fixed_last {x : H} (hp : Relations (r :: rs) (x :: (xs ++ [y])))
    (hu : UniqueWords (r :: rs) (x :: (xs ++ [y]))) (hb : Bounded (r :: rs))
    (hc : y ∈ Subgroup.center H) :
    ∃ as, r.images = as ++ [2 ^ xs.length] ∧ as.length = xs.length := by
  rw [Relations] at hp
  have hl : rs.length = xs.length + 1 := by simpa using hp.1.length.symm
  have ha : r.images ≠ [] := by
    intro h
    have hm := hb.2.1
    rw [h, List.length_nil, hl] at hm
    omega
  obtain ⟨as, a, he⟩ := exists_eq_append_singleton r.images ha
  have eq := hp.2.2
  rw [he, List.map_append, List.map_append] at eq
  have heq : x * y * x⁻¹ = word (xs ++ [y]) a := by
    simpa using (List.append_inj' eq rfl).2
  have hw : word (xs ++ [y]) a = word (xs ++ [y]) (2 ^ xs.length) := by
    rw [← heq, append_last, Subgroup.mem_center_iff.mp hc x, mul_assoc, mul_inv_cancel, mul_one]
  have ha' := hu.tail (hb.2.2.2 a (by simp [he]))
    (by rw [hl]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) hw
  subst a
  exact ⟨as, he, by simpa [he, hl] using hb.2.1⟩

private theorem comm_bit {x : H} {w : G}
    (hp : Relations (r :: rs) (x :: (xs ++ [y])))
    (hu : UniqueWords (r :: rs) (x :: (xs ++ [y]))) (hb : Bounded (r :: rs))
    (hc : y ∈ Subgroup.center H)
    (hq : Relations (liftCode (r :: rs) bits) (w :: ((ys ++ [u]) ++ [z]))) (hz : z ≠ 1) :
    w * u = u * w ↔ bits.testBit r.images.length = false := by
  obtain ⟨as, he, ha⟩ := fixed_last hp hu hb hc
  rw [liftCode, Relations] at hq
  have hl : rs.length = ys.length + 1 := by simpa using hq.1.length.symm
  have hx : xs.length = ys.length := by simpa [hl] using hp.1.length
  have eq := hq.2.2
  obtain ⟨bs, hh⟩ := put_last rs.length as (2 ^ xs.length) (bits >>> 1)
  simp only [putRow, he, hh, List.append_assoc, List.singleton_append] at eq
  rw [List.map_append, List.map_append] at eq
  have hconj := (List.append_inj' eq rfl).2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, ← Nat.shiftRight_add, ha, hx,
    Nat.add_comm 1 ys.length] at hconj
  have hlt : 2 ^ ys.length < 2 ^ (ys ++ [u]).length := by
    rw [List.length_append, List.length_singleton]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨h0, h1⟩ := append_word (ys ++ [u]) z _ hlt
  rw [append_last] at h0 h1
  rw [List.length_append, List.length_singleton] at h1
  rw [← mul_inv_eq_iff_eq_mul, hconj.1, he, List.length_append, List.length_singleton,
    ha, hx, putWord, hl]
  simp only [List.append_assoc, List.singleton_append] at h0 h1
  simp only [Nat.testBit_shiftRight, Nat.add_zero]
  cases bits.testBit (ys.length + 1) <;> simp [h0, h1, hz]

theorem mask_iff (hp : Relations rs (xs ++ [y])) (hu : UniqueWords rs (xs ++ [y]))
    (hb : Bounded rs) (hc : y ∈ Subgroup.center H)
    (hq : Relations (liftCode rs bits) ((ys ++ [u]) ++ [z])) (hz : z ≠ 1) :
    bits &&& growthMask rs = 0 ↔ u ^ 2 = 1 ∧ ∀ w ∈ ys, w * u = u * w := by
  induction xs generalizing rs bits ys with
  | nil =>
    have hl : rs.length = 1 := by simpa using hp.length.symm
    have hl' : ys = [] := by simpa [hl] using hq.length
    subst ys
    obtain _ | ⟨r, rs⟩ := rs
    · contradiction
    have hne : rs = [] := by simpa using hl
    subst rs
    have hs : r.sq = 0 := by simpa using hb.2.2.1
    have hi : r.images.length = 0 := hb.2.1
    rw [mask_step, hi]
    have eq : u ^ 2 = word [z] (putWord 0 0 bits) := by
      exact hq.2.1.trans (congrArg (fun a => word [z] (putWord 0 a bits)) hs)
    rw [eq, putWord]
    cases bits.testBit 0 <;> simp [growthMask, word, hz]
  | cons x xs ih =>
    cases rs with
    | nil => exact False.elim hp
    | cons r rs =>
      cases ys with
      | nil =>
        have hl := hp.length
        have hl' := hq.length
        simp only [List.length_append, List.length_cons, List.length_nil, liftCode_length] at hl hl'
        omega
      | cons w ys =>
        rw [mask_step, ← comm_bit hp hu hb hc hq hz]
        rw [liftCode, List.cons_append, List.cons_append, Relations] at hq
        rw [List.cons_append, Relations] at hp
        rw [ih hp.1 hu.tail hb.1 hq.1, List.forall_mem_cons]
        exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

end Growth

variable {G H : Type} [Group G] [Group H] {p : List ℕ} {rs : Code}
  {xs : List H} {y : H} {ys : List G} {z : G} {bits : ℕ}

/-- Schon die Zentralität des letzten Erzeugers im Elternobjekt genügt,
um die Gleichheit beider ausführbarer Tests zu beweisen. -/
theorem Presents.growsFast_eq (hp : Presents rs (xs ++ [y])) (hc : y ∈ Subgroup.center H)
    (hb : Bounded rs) (hq : Presents (liftCode rs bits) (ys ++ [z])) :
    growsFast rs bits = grows rs bits := by
  obtain ⟨_, _, _, hz, hzc, _⟩ := hp.project hq hb (liftCode_ok rs bits)
  have hn : ys ≠ [] := by
    intro h
    have hl := hq.rels.length
    simp [h, ← hp.rels.length] at hl
  obtain ⟨ys, u, rfl⟩ := exists_eq_append_singleton ys hn
  have hl : rs.length = ys.length + 1 := by simpa using hq.rels.length.symm
  have hi : rs.length - 1 < (liftCode rs bits).length := by rw [liftCode_length]; omega
  have hlt : 2 ^ ys.length < 2 ^ (ys ++ [u]).length := by
    rw [List.length_append, List.length_singleton]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hw : word ((ys ++ [u]) ++ [z]) (2 ^ (rs.length - 1)) = u := by
    rw [hl, Nat.add_sub_cancel, (Extension.append_word _ z _ hlt).1, Extension.append_last]
  apply Bool.eq_iff_iff.mpr
  rw [growsFast, grows, Bool.not_eq_true', ← Bool.not_eq_true,
    hq.terminal_iff (liftCode_bounded hb bits) _ hi, hw, hq.mem_center_iff]
  have hzu : z * u = u * z := (Subgroup.mem_center_iff.mp hzc u).symm
  have hiff := Growth.mask_iff hp.rels hp.unique hb hc hq.rels hz
  simp only [bne_iff_ne, Ne, hiff, List.forall_mem_append, List.forall_mem_singleton,
    hzu, and_true]

theorem Presents.growsFast_iff (hp : Presents rs (xs ++ [y])) (hh : HasShape H (p ++ [1]))
    (hs : ∀ v : H, v ∈ series H p.length ↔ v = 1 ∨ v = y) (hb : Bounded rs)
    (hq : Presents (liftCode rs bits) (ys ++ [z])) :
    HasShape G ((p ++ [1]) ++ [1]) ↔ growsFast rs bits = true := by
  have : Finite H := Finite.of_equiv _ hp.indexEquiv
  have hc : y ∈ Subgroup.center H :=
    ((series_succ_eq_bot_iff p.length).mp hh.last.2).2 ((hs y).mpr (Or.inr rfl))
  rw [hp.growsFast_eq hc hb hq, hp.grows_iff hh hs hb hq]

theorem Presents.growsFast_last (hp : Presents rs (xs ++ [y])) (hh : HasShape H (p ++ [1]))
    (hs : ∀ v : H, v ∈ series H p.length ↔ v = 1 ∨ v = y) (hb : Bounded rs)
    (hq : Presents (liftCode rs bits) (ys ++ [z])) (h : growsFast rs bits = true) :
    ∀ v : G, v ∈ series G (p ++ [1]).length ↔ v = 1 ∨ v = z :=
  hp.lift_last hh hb hq ((hp.growsFast_iff hh hs hb hq).mpr h)

end Gruppen2048.PC
