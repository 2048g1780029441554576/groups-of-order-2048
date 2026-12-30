module

public import Gruppen2048.IndexTwo
public import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Ring

/-!
# Normalformen bei zyklischer Untergruppe vom Index zwei

Es sei x ein Element der Ordnung 1024 und y ein Vertreter der zweiten
Nebenklasse. Die beiden Relationen yxy⁻¹ = xᵃ und y² = xᵇ werden durch
die Konjugation eingeschränkt. Der Wechsel von y zu xʲy belässt den
Exponenten a und addiert (1 + a)j zum Exponenten b modulo 1024.
-/

@[expose] public section

namespace Gruppen2048

namespace IndexNormalize

/-- Für a = 2t + 1 folgt 256 ∣ t(t + 1). Da einer der beiden Faktoren
ungerade ist, muss der andere selbst durch 256 teilbar sein. -/
private theorem roots {a : ℕ} (ha : a < 1024) (h : a * a % 1024 = 1) :
    a = 1 ∨ a = 513 ∨ a = 511 ∨ a = 1023 := by
  have h2 : (a % 2) * (a % 2) % 2 = 1 := by
    rw [← Nat.mul_mod, ← Nat.mod_mod_of_dvd _ (show 2 ∣ 1024 by decide), h]
  have ha2 : a % 2 ≠ 0 := by intro he; rw [he] at h2; contradiction
  obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t + 1 := ⟨a / 2, by omega⟩
  have hd : 256 ∣ t * (t + 1) := by
    rw [show (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 by ring] at h
    omega
  have hdiv : 256 ∣ t ∨ 256 ∣ (t + 1) := by
    by_cases ht : 2 ∣ t
    · have hodd : Odd (t + 1) := ⟨t / 2, by omega⟩
      exact .inl (((Nat.coprime_two_left.mpr hodd).pow_left 8).dvd_of_dvd_mul_right hd)
    · have hodd : Odd t := ⟨t / 2, by omega⟩
      exact .inr (((Nat.coprime_two_left.mpr hodd).pow_left 8).dvd_of_dvd_mul_left hd)
  omega

/-- Wahl des neuen Vertreters. Bei a = 513 nutzen wir, dass 257 sein
eigenes Inverses modulo 512 ist. Für a = 511 vertauscht j = 1 die beiden
möglichen Quadrate. Bei a = 1023 müssen beide erhalten bleiben. -/
private theorem shift {a b : ℕ} (ha : a < 1024) (hb : b < 1024)
    (hs : a * a % 1024 = 1) (hf : a * b % 1024 = b) (he : 2 ∣ b) :
    ∃ j : ℕ, (a, (j + a * j + b) % 1024) ∈ normalPairs := by
  rcases roots ha hs with rfl | rfl | rfl | rfl
  · let j := 512 - b / 2
    have hz : (j + 1 * j + b) % 1024 = 0 := by unfold j; omega
    exact ⟨j, by rw [hz]; decide⟩
  · let j := 257 * (512 - b / 2)
    have hz : (j + 513 * j + b) % 1024 = 0 := by unfold j; omega
    exact ⟨j, by rw [hz]; decide⟩
  · have hb' : b = 0 ∨ b = 512 := by omega
    rcases hb' with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · have hb' : b = 0 ∨ b = 512 := by omega
    rcases hb' with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩

variable {G : Type} [Group G] {x y : G} {a b : ℕ}

/-- Jede Elementordnung einer nichtzyklischen Gruppe der Ordnung 2048
teilt bereits 1024. -/
private theorem exponent_bound [Finite G] (hc : Nat.card G = 2048) (hn : ¬ IsCyclic G)
    (y : G) : y ^ 1024 = 1 := by
  have hd : orderOf y ∣ 2 ^ 11 := by
    rw [show 2 ^ 11 = 2048 by decide, ← hc]
    exact orderOf_dvd_natCard _
  obtain ⟨i, hi, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hi' : i ≠ 11 := by
    intro he
    apply hn
    apply isCyclic_of_orderOf_eq_card y
    rw [ho, he, hc]
    decide
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [ho]
  exact Nat.pow_dvd_pow 2 (show i ≤ 10 by omega)

private theorem representative [Finite G] (hx : orderOf x = 1024)
    (h : y ∈ Subgroup.zpowers x) : ∃ a : ℕ, a < 1024 ∧ y = x ^ a := by
  have hp := (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.mpr h
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hp
  refine ⟨n % 1024, Nat.mod_lt _ (by decide), ?_⟩
  rw [← hx, pow_mod_orderOf]

private theorem conjugate_pow (ha : y * x * y⁻¹ = x ^ a) (n : ℕ) :
    y * x ^ n * y⁻¹ = x ^ (a * n) := by
  change MulAut.conj y (x ^ n) = _
  rw [map_pow, MulAut.conj_apply, ha, pow_mul]

/-- Zweimaliges Konjugieren durch y entspricht Konjugieren durch eine
Potenz von x. Ferner bleibt y² unter Konjugation durch y fest. -/
private theorem congruences (hx : orderOf x = 1024) (ha : y * x * y⁻¹ = x ^ a)
    (hb : y ^ 2 = x ^ b) (hb' : b < 1024) :
    a * a % 1024 = 1 ∧ a * b % 1024 = b := by
  have h1 : x ^ (a * a) = x ^ 1 := by
    calc
      x ^ (a * a) = y * (y * x * y⁻¹) * y⁻¹ := by
        rw [← conjugate_pow ha, ha]
      _ = y ^ 2 * x * (y ^ 2)⁻¹ := by simp [sq, mul_assoc]
      _ = x ^ 1 := by rw [hb, ← pow_succ, pow_succ', mul_inv_cancel_right, pow_one]
  have h2 : x ^ (a * b) = x ^ b := by
    rw [← conjugate_pow ha, ← hb, ← pow_succ', pow_succ, mul_inv_cancel_right]
  rw [pow_inj_mod, hx] at h1 h2
  rw [Nat.mod_eq_of_lt hb'] at h2
  exact ⟨h1, h2⟩

/-- Der Wechsel des Nebenklassenvertreters bewirkt genau den berechneten
Wechsel der beiden Exponenten. -/
private theorem shifted_pair (hx : orderOf x = 1024) (hy : y ∉ Subgroup.zpowers x)
    (ha : y * x * y⁻¹ = x ^ a) (hb : y ^ 2 = x ^ b) (j : ℕ) :
    HasPair G (a, (j + a * j + b) % 1024) := by
  refine ⟨x, x ^ j * y, hx, ?_, ?_, ?_⟩
  · have hj : x ^ j ∈ Subgroup.zpowers x :=
      (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) j
    exact fun h ↦ hy (((Subgroup.zpowers x).mul_mem_cancel_left hj).mp h)
  · calc
      x ^ j * y * x * (x ^ j * y)⁻¹ = x ^ j * (y * x * y⁻¹) * (x ^ j)⁻¹ := by
        simp [mul_assoc]
      _ = x ^ a := by rw [ha, ← pow_add, Nat.add_comm, pow_add, mul_inv_cancel_right]
  · change (x ^ j * y) ^ 2 = x ^ ((j + a * j + b) % 1024)
    calc
      (x ^ j * y) ^ 2 = x ^ j * (y * x ^ j * y⁻¹) * y ^ 2 := by simp [sq, mul_assoc]
      _ = x ^ (j + a * j + b) := by rw [conjugate_pow ha, hb, pow_add, pow_add]
      _ = _ := by rw [← hx, pow_mod_orderOf]

end IndexNormalize

open IndexNormalize in
/-- Jede nichtzyklische Gruppe der Ordnung 2048 mit einem Element der
Ordnung 1024 besitzt ein Erzeugerpaar in einer der fünf Normalformen. -/
theorem index_normalize {G : Type} [Group G] [Finite G] (hc : Nat.card G = 2048)
    (hn : ¬ IsCyclic G) (x : G) (hx : orderOf x = 1024) :
    ∃ p ∈ normalPairs, HasPair G p := by
  have hi : (Subgroup.zpowers x).index = 2 := by
    have h := (Subgroup.zpowers x).card_mul_index
    rw [Nat.card_zpowers, hx, hc] at h
    omega
  have : (Subgroup.zpowers x).Normal := Subgroup.normal_of_index_eq_two hi
  obtain ⟨y, hy⟩ : ∃ y : G, y ∉ Subgroup.zpowers x := by
    by_contra! h
    exact hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, (Subgroup.eq_top_iff' _).mpr h⟩)
  obtain ⟨a, ha', ha⟩ := representative hx
    (Subgroup.Normal.conj_mem x (Subgroup.mem_zpowers x) y)
  obtain ⟨b, hb', hb⟩ := representative hx (Subgroup.sq_mem_of_index_two hi y)
  obtain ⟨hs, hf⟩ := congruences hx ha hb hb'
  have he : 2 ∣ b := by
    have h : x ^ (b * 512) = 1 := by
      rw [pow_mul, ← hb, ← pow_mul]
      exact exponent_bound hc hn y
    rw [← orderOf_dvd_iff_pow_eq_one, hx] at h
    omega
  obtain ⟨j, hj⟩ := shift ha' hb' hs hf he
  exact ⟨_, hj, shifted_pair hx hy ha hb j⟩

end Gruppen2048
