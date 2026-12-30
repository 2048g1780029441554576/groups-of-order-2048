module

public import Gruppen2048.PcInvariantGridBasis

/-!
# Die Wirkung der ersten vier Erzeuger auf das Endstück

Aus den beiden geprüften Basisbildern folgt die lineare Wirkung der
Konjugation auf alle Punkte. Die Potenzabbildung auf einer Nebenklasse
ergibt sich daraus durch Hinzufügen der Koordinaten des Vertreterquadrats.
-/

@[expose] public section

namespace Gruppen2048.PC.Grid

variable {G : Type} [Group G] {rs : Code} {xs : List G} {g : Grid}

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

theorem word_split (xs : List G) (n lo hi : ℕ) (hl : lo < 2 ^ n) :
    word xs (lo + 2 ^ n * hi) = word (xs.drop n) hi * word xs lo := by
  induction n generalizing lo xs with
  | zero =>
    have : lo = 0 := by simpa using hl
    simp [this, word_zero]
  | succ n ih =>
    cases xs with
    | nil => simp [word]
    | cons x xs =>
      have he : (lo + 2 ^ (n + 1) * hi).testBit 0 = lo.testBit 0 := by
        rw [Nat.testBit_zero, Nat.testBit_zero, pow_succ' 2 n, mul_assoc]
        simp
      have hh : (lo + 2 ^ (n + 1) * hi) >>> 1 = lo >>> 1 + 2 ^ n * hi := by
        rw [shr_one_eq, shr_one_eq, pow_succ' 2 n, mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      rw [word, word, he, hh, List.drop_succ_cons, ih _ _ (shr_one_lt hl)]
      split <;> simp only [mul_assoc]

structure Model (g : Grid) (rs : Code) (xs : List G) : Prop where
  hp : Presents rs xs
  hb : Bounded rs
  hl : 4 ≤ rs.length
  hv : g.valid (rs.drop 4) = true
  hc : g.check rs = true

namespace Model

variable (h : Model g rs xs)
include h

theorem add (v w : Point) :
    g.pt (xs.drop 4) (v+w) = g.pt (xs.drop 4) v * g.pt (xs.drop 4) w := by
  obtain ⟨hr, hu, hb⟩ := drop_spec h.hp.rels h.hp.unique h.hb 4
  exact pt_add hr hu hb h.hv v w

theorem size : 2 ^ rs.length = 16 * 2 ^ (rs.drop 4).length := by
  rw [List.length_drop, ← Nat.pow_add (a := 2) (m := 4), Nat.add_sub_of_le h.hl]

theorem low_lt {u : ℕ} (hu : u < 16) : u < 2 ^ rs.length :=
  hu.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) h.hl)

theorem high_lt (a b : ℕ) : 16 * g.pack a b < 2 ^ rs.length := by
  rw [h.size]
  exact Nat.mul_lt_mul_of_pos_left (pack_lt h.hv a b) (by decide)

omit h in
theorem high_eq (a b : ℕ) :
    word xs (16 * g.pack a b) = g.pt (xs.drop 4) (a,b) := by
  simpa only [zero_add, word_zero, mul_one, pt, show (2:ℕ)^4 = 16 by decide] using
    word_split xs 4 0 (g.pack a b) (by decide)

theorem repr (x : ℕ) (hx : x < 2 ^ rs.length) :
    word xs x = g.pt (xs.drop 4) (g.coord (x / 16)) * word xs (x % 16) := by
  have hh : x / 16 < 2 ^ (rs.drop 4).length := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm, ← h.size]
    exact hx
  rw [pt, pack_coord h.hv _ hh, ← word_split xs 4 (x % 16) _ (Nat.mod_lt _ (by decide))]
  exact congrArg (word xs) (Nat.mod_add_div x 16).symm

theorem prod (a b : ℕ) (ha : a < 2 ^ rs.length) (hb : b < 2 ^ rs.length) :
    word xs a * word xs b = g.pt (xs.drop 4) (g.coord (Quick.fast rs a b / 16)) *
      word xs (Quick.fast rs a b % 16) := by
  rw [Quick.fast_eq h.hp.rels h.hp.unique h.hb _ _ ha hb, ← h.hp.rels.word_mul]
  exact h.repr _ (h.hb.mul_lt ha hb)

theorem conj_step (u : ℕ) (hu : u < 16) :
    word xs u * g.pt (xs.drop 4) (1,0) = g.pt (xs.drop 4) (g.frame rs u).1 * word xs u ∧
    word xs u * g.pt (xs.drop 4) (0,1) = g.pt (xs.drop 4) (g.frame rs u).2 * word xs u := by
  have hc := h.hc
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨ha,hb⟩ := hc u hu
  rw [← high_eq 1 0, ← high_eq 0 1, h.prod u _ (h.low_lt hu) (h.high_lt _ _),
    h.prod u _ (h.low_lt hu) (h.high_lt _ _), ha, hb]
  exact ⟨rfl,rfl⟩

omit h in
private theorem linear_add (A B v w : Point) :
    linear A B (v + w) = linear A B v + linear A B w := by
  apply Prod.ext <;> simp only [linear, Prod.fst_add, Prod.snd_add, Nat.add_mul] <;> omega

theorem conj (u : ℕ) (hu : u < 16) (v : Point) :
    word xs u * g.pt (xs.drop 4) v =
      g.pt (xs.drop 4) (linear (g.frame rs u).1 (g.frame rs u).2 v) * word xs u := by
  let L := linear (g.frame rs u).1 (g.frame rs u).2
  let ok (w : Point) := word xs u * g.pt (xs.drop 4) w =
    g.pt (xs.drop 4) (L w) * word xs u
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

theorem square (u : ℕ) (hu : u < 16) (v : Point) :
    (g.pt (xs.drop 4) v * word xs u)^2 =
      g.pt (xs.drop 4) (g.affine rs u v) * word xs (Quick.fast rs u u % 16) := by
  rw [sq, ← mul_assoc, mul_assoc (g.pt _ _) (word xs u), h.conj u hu,
    ← mul_assoc, mul_assoc, h.prod u u (h.low_lt hu) (h.low_lt hu), affine, h.add, h.add,
    mul_assoc]
  simp only [mul_assoc]

theorem identity (u : ℕ) (hu : u < 16) (v : Point) :
    g.pt (xs.drop 4) v * word xs u = 1 ↔
      (u = 0 ∧ v.1 % g.m = 0) ∧ v.2 % g.n = 0 := by
  rw [pt, ← word_split xs 4 u _ hu]
  have hl : u + 2 ^ 4 * g.pack v.1 v.2 < 2 ^ rs.length := by
    rw [h.size]
    have := pack_lt h.hv v.1 v.2
    omega
  have he : word xs (u + 2 ^ 4 * g.pack v.1 v.2) = 1 ↔ u + 2 ^ 4 * g.pack v.1 v.2 = 0 :=
    ⟨h.hp.eq_zero_of_word_eq_one hl, fun e => by rw [e, word_zero]⟩
  rw [he, and_assoc, ← eq_zero_iff h.hv]
  omega

theorem killed_iff (k u : ℕ) (hu : u < 16) (v : Point) :
    g.killed rs k u v = true ↔ (g.pt (xs.drop 4) v * word xs u) ^ (2 ^ k : ℕ) = 1 := by
  induction k generalizing u v with
  | zero =>
    simp only [killed, pow_zero, pow_one, Bool.and_eq_true, beq_iff_eq, h.identity u hu]
  | succ k ih =>
    rw [killed, pow_succ' 2 k, pow_mul, h.square u hu, ih _ (Nat.mod_lt _ (by decide))]

end Model

end Gruppen2048.PC.Grid
