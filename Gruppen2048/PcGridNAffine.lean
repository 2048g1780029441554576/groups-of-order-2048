module

public import Gruppen2048.PcGridNBase

/-! Die affine Quadratregel für eine beliebig lange Anfangsfolge. -/

@[expose] public section

namespace Gruppen2048.PC.GridN

open Grid

variable {G : Type} [Group G] {rs : Code} {xs : List G} {g : Grid} {d : ℕ}

private theorem drop_spec (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    (n : ℕ) : Relations (rs.drop n) (xs.drop n) ∧ UniqueWords (rs.drop n) (xs.drop n) ∧
      Bounded (rs.drop n) := by
  induction n generalizing rs xs with
  | zero => exact ⟨hr, hu, hb⟩
  | succ n ih =>
    cases rs with
    | nil =>
      cases xs with
      | nil => exact ⟨hr, hu, hb⟩
      | cons => contradiction
    | cons r rs =>
      cases xs with
      | nil => contradiction
      | cons x xs => exact ih hr.1 hu.tail hb.1

structure Model (d : ℕ) (g : Grid) (rs : Code) (xs : List G) : Prop where
  hp : Presents rs xs
  hb : Bounded rs
  hl : d ≤ rs.length
  hv : g.valid (rs.drop d) = true
  hc : GridN.check d g rs = true

namespace Model

variable (h : Model d g rs xs)
include h

theorem add (v w : Point) :
    g.pt (xs.drop d) (v+w) = g.pt (xs.drop d) v * g.pt (xs.drop d) w := by
  obtain ⟨hr, hu, hb⟩ := drop_spec h.hp.rels h.hp.unique h.hb d
  exact pt_add hr hu hb h.hv v w

theorem size : 2 ^ rs.length = (2 ^ d) * 2 ^ (rs.drop d).length := by
  rw [List.length_drop, ← Nat.pow_add (a := 2) (m := d), Nat.add_sub_of_le h.hl]

theorem low_lt {u : ℕ} (hu : u < (2 ^ d)) : u < 2 ^ rs.length :=
  hu.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) h.hl)

theorem high_lt (a b : ℕ) : (2 ^ d) * g.pack a b < 2 ^ rs.length := by
  rw [h.size]
  exact Nat.mul_lt_mul_of_pos_left (pack_lt h.hv a b) (Nat.two_pow_pos _)

omit h in
theorem high_eq (d : ℕ) (a b : ℕ) :
    word xs ((2 ^ d) * g.pack a b) = g.pt (xs.drop d) (a,b) := by
  simpa only [zero_add, word_zero, mul_one, pt] using
    word_split xs d 0 (g.pack a b) (Nat.two_pow_pos _)

theorem repr (x : ℕ) (hx : x < 2 ^ rs.length) :
    word xs x = g.pt (xs.drop d) (g.coord (x / (2 ^ d))) * word xs (x % (2 ^ d)) := by
  have hh : x / (2 ^ d) < 2 ^ (rs.drop d).length := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← h.size]
    exact hx
  rw [pt, pack_coord h.hv _ hh, ← word_split xs d (x % (2 ^ d)) _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  exact congrArg (word xs) (Nat.mod_add_div x (2 ^ d)).symm

theorem prod (a b : ℕ) (ha : a < 2 ^ rs.length) (hb : b < 2 ^ rs.length) :
    word xs a * word xs b = g.pt (xs.drop d) (g.coord (Quick.fast rs a b / (2 ^ d))) *
      word xs (Quick.fast rs a b % (2 ^ d)) := by
  rw [Quick.fast_eq h.hp.rels h.hp.unique h.hb _ _ ha hb, ← h.hp.rels.word_mul]
  exact h.repr _ (h.hb.mul_lt ha hb)

theorem conj_step (u : ℕ) (hu : u < (2 ^ d)) :
    word xs u * g.pt (xs.drop d) (1,0) = g.pt (xs.drop d) (GridN.frame d g rs u).1 * word xs u ∧
    word xs u * g.pt (xs.drop d) (0,1) = g.pt (xs.drop d) (GridN.frame d g rs u).2 * word xs u := by
  have hc := h.hc
  simp only [GridN.check, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨ha,hb⟩ := hc.2 u hu
  rw [← high_eq d 1 0, ← high_eq d 0 1, h.prod u _ (h.low_lt hu) (h.high_lt _ _),
    h.prod u _ (h.low_lt hu) (h.high_lt _ _), ha, hb]
  exact ⟨rfl,rfl⟩

omit h in
private theorem linear_add (A B v w : Point) :
    linear A B (v + w) = linear A B v + linear A B w := by
  apply Prod.ext <;> simp only [linear, Prod.fst_add, Prod.snd_add, Nat.add_mul] <;> omega

theorem conj (u : ℕ) (hu : u < (2 ^ d)) (v : Point) :
    word xs u * g.pt (xs.drop d) v =
      g.pt (xs.drop d) (linear (GridN.frame d g rs u).1 (GridN.frame d g rs u).2 v) * word xs u := by
  let L := linear (GridN.frame d g rs u).1 (GridN.frame d g rs u).2
  let ok (w : Point) := word xs u * g.pt (xs.drop d) w =
    g.pt (xs.drop d) (L w) * word xs u
  have add_ok (v w : Point) (hv : ok v) (hw : ok w) : ok (v + w) := by
    unfold ok at *
    rw [h.add, show L (v+w) = L v + L w from linear_add _ _ _ _, h.add,
      ← mul_assoc, hv, mul_assoc, hw, mul_assoc]
  have ok₁ : ok (1,0) := by simpa [ok, L, linear] using (h.conj_step u hu).1
  have ok₂ : ok (0,1) := by simpa [ok, L, linear] using (h.conj_step u hu).2
  obtain ⟨a,b⟩ := v
  change ok (a,b)
  induction a with
  | zero =>
    induction b with
    | zero =>
      have he : g.pack 0 0 = 0 := (eq_zero_iff h.hv _ _).mpr (by simp)
      simp [ok, L, linear, pt, he, word_zero]
    | succ b ih => exact add_ok (0,b) (0,1) ih ok₂
  | succ a ih => exact add_ok (a,b) (1,0) ih ok₁

theorem square (u : ℕ) (hu : u < (2 ^ d)) (v : Point) :
    (g.pt (xs.drop d) v * word xs u)^2 =
      g.pt (xs.drop d) (GridN.affine d g rs u v) * word xs (Quick.fast rs u u % (2 ^ d)) := by
  rw [sq, ← mul_assoc, mul_assoc (g.pt _ _) (word xs u), h.conj u hu,
    ← mul_assoc, mul_assoc, h.prod u u (h.low_lt hu) (h.low_lt hu), GridN.affine, act, h.add, h.add,
    mul_assoc]
  simp only [mul_assoc]

end Model

end Gruppen2048.PC.GridN
