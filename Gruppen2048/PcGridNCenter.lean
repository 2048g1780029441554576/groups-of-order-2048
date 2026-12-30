module

public import Gruppen2048.PcGridNAffine

/-! Bestimmung der Zentralität in den affinen Koordinaten. -/

@[expose] public section

namespace Gruppen2048.PC.GridN.Model

open Grid

variable {G : Type} [Group G] {rs : Code} {xs : List G} {g : Grid} {d : ℕ}
  (h : Model d g rs xs)
include h

theorem index_lt {u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ (rs.drop d).length) :
    u + 2 ^ d * v < 2 ^ rs.length := by
  calc
    _ < 2 ^ d + 2 ^ d * v := Nat.add_lt_add_right hu _
    _ = 2 ^ d * (v + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := by rw [h.size]; exact Nat.mul_le_mul_left _ hv

private theorem coord_pack (a b : ℕ) :
    g.coord (g.pack a b) = (a % g.m,b % g.n) := by
  have hv := h.hv
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hc := (Bool.and_eq_true_iff.mp h.hc).1
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  simpa only [pack, Nat.mod_mod] using hc _ (Nat.mod_lt a hv.1.1.1) _ (Nat.mod_lt b hv.1.1.2)

private theorem pack_eq (x y : Point) :
    g.pack x.1 x.2 = g.pack y.1 y.2 ↔ x.1 % g.m = y.1 % g.m ∧ x.2 % g.n = y.2 % g.n := by
  constructor
  · intro he
    have hh := congrArg g.coord he
    simpa only [h.coord_pack, Prod.mk.injEq] using hh
  · rintro ⟨ha,hb⟩
    simp only [pack, ha, hb]

theorem same {u w : ℕ} (hu : u < 2 ^ d) (hw : w < 2 ^ d) (v v' : Point) :
    g.pt (xs.drop d) v * word xs u = g.pt (xs.drop d) v' * word xs w ↔
      (u = w ∧ v.1 % g.m = v'.1 % g.m) ∧ v.2 % g.n = v'.2 % g.n := by
  rw [pt, pt, ← word_split xs d u _ hu, ← word_split xs d w _ hw, and_assoc, ← h.pack_eq]
  constructor
  · intro he
    have he' := h.hp.unique (h.index_lt hu (pack_lt h.hv _ _))
      (h.index_lt hw (pack_lt h.hv _ _)) he
    have huw := congrArg (· % (2 ^ d)) he'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at huw
    subst w
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he')⟩
  · rintro ⟨he, he'⟩
    rw [he, he']

theorem identity (u : ℕ) (hu : u < 2 ^ d) (v : Point) :
    isOne g u v = true ↔ g.pt (xs.drop d) v * word xs u = 1 := by
  have he : g.pack 0 0 = 0 := (eq_zero_iff h.hv _ _).mpr (by simp)
  have he' := h.same hu (Nat.two_pow_pos d) v (0,0)
  rw [show g.pt (xs.drop d) (0,0) = 1 by rw [pt]; simp [he, word_zero], word_zero,
    one_mul] at he'
  simpa only [isOne, Bool.and_eq_true, beq_iff_eq, Nat.zero_mod] using he'.symm

theorem comm_iff {u w : ℕ} (hu : u < 2 ^ d) (hw : w < 2 ^ d) (v : Point) :
    comm d g rs u w v = true ↔
      Commute (g.pt (xs.drop d) v * word xs u) (word xs w) := by
  change _ ↔ g.pt _ v * word xs u * word xs w = word xs w * (g.pt _ v * word xs u)
  rw [mul_assoc, ← mul_assoc (word xs w), h.conj w hw, mul_assoc (g.pt _ _) (word xs w),
    h.prod u w (h.low_lt hu) (h.low_lt hw), h.prod w u (h.low_lt hw) (h.low_lt hu),
    ← mul_assoc, ← mul_assoc _ (g.pt _ (g.coord (Quick.fast rs w u / 2 ^ d))),
    ← h.add, ← h.add, h.same (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.mod_lt _ (Nat.two_pow_pos d))]
  simp only [comm, act, Bool.and_eq_true, beq_iff_eq]

private theorem fixes_bit {u : ℕ} (hu : u < 2 ^ d) (a b : ℕ) :
    Quick.fast rs u (2 ^ d * g.pack a b) = u + 2 ^ d * g.pack a b ↔
      Commute (word xs u) (g.pt (xs.drop d) (a,b)) := by
  rw [Quick.fast_eq h.hp.rels h.hp.unique h.hb _ _ (h.low_lt hu) (h.high_lt _ _)]
  have he : ∀ i j, i < 2 ^ rs.length → j < 2 ^ rs.length →
      (i = j ↔ word xs i = word xs j) :=
    fun _ _ hi hj => ⟨congrArg _, h.hp.unique hi hj⟩
  rw [he _ _ (h.hb.mul_lt (h.low_lt hu) (h.high_lt _ _)) (h.index_lt hu (pack_lt h.hv _ _)),
    h.hp.rels.word_mul, high_eq, word_split xs d u _ hu]
  rfl

theorem fixes_iff {u : ℕ} (hu : u < 2 ^ d) :
    fixes d g rs u = true ↔ ∀ v, Commute (word xs u) (g.pt (xs.drop d) v) := by
  simp only [fixes, Bool.and_eq_true, beq_iff_eq, h.fixes_bit hu]
  refine ⟨?_, fun he => ⟨he _, he _⟩⟩
  rintro ⟨ha, hb⟩ ⟨a, b⟩
  have step (v w : Point) (hv : Commute (word xs u) (g.pt (xs.drop d) v))
      (hw : Commute (word xs u) (g.pt (xs.drop d) w)) :
      Commute (word xs u) (g.pt (xs.drop d) (v+w)) := by
    rw [h.add]
    exact hv.mul_right hw
  induction a with
  | zero =>
    induction b with
    | zero =>
      have he : g.pack 0 0 = 0 := (eq_zero_iff h.hv _ _).mpr (by simp)
      simp [pt, he, word_zero]
    | succ b ih => exact step (0,b) (0,1) ih hb
  | succ a ih => exact step (a,b) (1,0) ih ha

theorem central_iff {u : ℕ} (hu : u < 2 ^ d) (v : Point) :
    central d g rs u v = true ↔ g.pt (xs.drop d) v * word xs u ∈ Subgroup.center G := by
  have hc (w : Point) : Commute (g.pt (xs.drop d) v) (g.pt (xs.drop d) w) := by
    change g.pt _ v * g.pt _ w = g.pt _ w * g.pt _ v
    rw [← h.add, ← h.add, add_comm]
  simp only [central, Bool.and_eq_true, List.all_eq_true, List.mem_range, h.fixes_iff hu]
  constructor
  · rintro ⟨hfix, hmul⟩
    rw [h.hp.mem_center_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← word_single xs i hi]
    by_cases hj : i < d
    · exact ((h.comm_iff hu (Nat.pow_lt_pow_right (by decide) hj) v).mp
        (hmul i hj)).symm.eq
    · have hlt : 2 ^ i < 2 ^ rs.length :=
        Nat.pow_lt_pow_right (by decide) (by rwa [← h.hp.rels.length])
      have hz : (2 ^ i) % (2 ^ d) = 0 := Nat.mod_eq_zero_of_dvd
        (pow_dvd_pow 2 (Nat.le_of_not_gt hj))
      rw [h.repr _ hlt, hz, word_zero, mul_one]
      exact ((hc _).mul_left (hfix _)).symm.eq
  · intro hm
    rw [Subgroup.mem_center_iff] at hm
    constructor
    · intro w
      have hh := hm (g.pt (xs.drop d) w)
      rw [← mul_assoc, (hc w).symm.eq, mul_assoc, mul_assoc] at hh
      exact mul_left_cancel hh.symm
    · intro i hi
      exact (h.comm_iff hu (Nat.pow_lt_pow_right (by decide) hi) v).mpr (hm _).symm

theorem power_iff (f : ℕ → Point → Bool) (P : G → Prop)
    (hf : ∀ u < 2 ^ d, ∀ v, f u v = true ↔ P (g.pt (xs.drop d) v * word xs u))
    (k u : ℕ) (hu : u < 2 ^ d) (v : Point) :
    power d g rs f k u v = true ↔ P ((g.pt (xs.drop d) v * word xs u) ^ (2 ^ k : ℕ)) := by
  induction k generalizing u v with
  | zero => rw [power, hf u hu, pow_zero, pow_one]
  | succ k ih =>
    rw [power, pow_succ' 2 k, pow_mul, h.square u hu, ih _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem test_iff (p : Probe) (u : ℕ) (hu : u < 2 ^ d) (v : Point) :
    test d g rs p u v = true ↔ p.holds (g.pt (xs.drop d) v * word xs u) := by
  induction p with
  | killed k =>
    rw [test, Probe.holds]
    exact h.power_iff _ (fun x => x = 1) h.identity k u hu v
  | central k =>
    rw [test, Probe.holds]
    exact h.power_iff _ (fun x => x ∈ Subgroup.center G) (fun _ => h.central_iff) k u hu v
  | both p q ih₁ ih₂ => rw [test, Probe.holds, Bool.and_eq_true, ih₁, ih₂]
  | neg p ih => rw [test, Probe.holds, Bool.not_eq_true', ← Bool.not_eq_true, ih]

end Gruppen2048.PC.GridN.Model
