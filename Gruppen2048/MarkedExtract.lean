module

public import Gruppen2048.Marked
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Markierte Daten aus einer zentralen zyklischen Erweiterung

Gegeben sei ein surjektiver Homomorphismus von G auf einen Vektorraum
über F, dessen Kern von einem zentralen Element t der Ordnung 2^h mit
h ≥ 2 erzeugt wird. Quadrate liefern eine lineare Abbildung und
Kommutatoren eine symmetrische alternierende biadditive Paarung.
Besitzt t eine Quadratwurzel, so ist die lineare Abbildung nicht null.
-/

@[expose] public section

namespace Gruppen2048.MarkedExtract

open Gruppen2048.Binary
open scoped commutatorElement

/-! ### Rechnen mit Bits -/

theorem bit_cases (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem bit_add_self (a : F) : a + a = 0 := by
  revert a
  decide

theorem vec_add_self {d : ℕ} (v : Vec d) : v + v = 0 :=
  funext fun i => bit_add_self (v i)

theorem val_natCast_bit (m : ℕ) : ((m : F)).val = m % 2 := by
  exact ZMod.val_natCast 2 m

theorem natCast_val_bit (a : F) : ((a.val : ℕ) : F) = a := by
  exact ZMod.natCast_zmod_val a

theorem val_one_bit : (1 : F).val = 1 := by
  rfl

theorem natCast_two_mul (k : ℕ) : ((2 * k : ℕ) : F) = 0 := by
  rw [Nat.two_mul, Nat.cast_add]
  exact bit_add_self _

/-! ### Potenzen eines Elements endlicher Ordnung -/

/-- Bei gerader Ordnung 2^h ist die Parität des Exponenten wohldefiniert. -/
theorem natCast_bit_eq_of_pow_eq {G : Type*} [Group G] {t : G} {h : ℕ}
    (hh : 1 ≤ h) (ho : orderOf t = 2 ^ h) {m n : ℕ} (e : t ^ m = t ^ n) :
    (m : F) = (n : F) := by
  have e1 : m ≡ n [MOD orderOf t] := pow_eq_pow_iff_modEq.1 e
  rw [ho] at e1
  have e2 : m ≡ n [MOD 2] := e1.of_dvd (dvd_pow_self 2 (by omega))
  exact (ZMod.natCast_eq_natCast_iff m n 2).2 e2

/-- Elemente der erzeugten Untergruppe sind Potenzen mit natürlichem Exponenten. -/
theorem exists_nat_pow {G : Type*} [Group G] {t g : G} {N : ℕ} (hN : 0 < N)
    (ht : t ^ N = 1) (hg : g ∈ Subgroup.zpowers t) : ∃ n : ℕ, g = t ^ n := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hg
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg k
  · exact ⟨n, by rw [← hk, hn, zpow_natCast]⟩
  · refine ⟨(N - 1) * n, ?_⟩
    have e : (N - 1) * n + n = N * n := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have e2 : t ^ ((N - 1) * n) * t ^ n = 1 := by
      rw [← pow_add, e, pow_mul, ht, one_pow]
    rw [← hk, hn, zpow_neg, zpow_natCast]
    exact inv_eq_of_mul_eq_one_left e2

/-! ### Bilder von Quadraten und Kommutatoren -/

variable {d h : ℕ} {G : Type*} [Group G] {t : G} {π : G →* Multiplicative (Vec d)}

theorem map_square (π : G →* Multiplicative (Vec d)) (x : G) : π (x ^ 2) = 1 := by
  have e : Multiplicative.toAdd (π x * π x)
      = Multiplicative.toAdd (1 : Multiplicative (Vec d)) := by
    rw [toAdd_mul, toAdd_one]
    exact vec_add_self _
  rw [pow_two, map_mul]
  exact Multiplicative.toAdd.injective e

theorem map_bracket (π : G →* Multiplicative (Vec d)) (x y : G) : π ⁅x, y⁆ = 1 := by
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_comm (π x) (π y), mul_inv_cancel_right, mul_inv_cancel]

/-- Das Element der zentralen Untergruppe der Ordnung 2, das zu einem Bit gehört. -/
def zeta (h : ℕ) (t : G) (a : F) : G := (t ^ (2 ^ (h - 1) : ℕ)) ^ a.val

theorem zeta_zero (h : ℕ) (t : G) : zeta h t 0 = 1 := by
  rw [zeta, ZMod.val_zero, pow_zero]

theorem zeta_one (h : ℕ) (t : G) : zeta h t 1 = t ^ (2 ^ (h - 1) : ℕ) := by
  rw [zeta, val_one_bit, pow_one]

/-- Die Voraussetzungen an die zentrale Erweiterung, ohne die Quadratwurzel von t. -/
structure CentralCyclic {d : ℕ} {G : Type*} [Group G] (h : ℕ) (t : G)
    (π : G →* Multiplicative (Vec d)) : Prop where
  two_le : 2 ≤ h
  onto : Function.Surjective π
  ker : π.ker = Subgroup.zpowers t
  order : orderOf t = 2 ^ h
  central : t ∈ Subgroup.center G

namespace CentralCyclic

/-! ### Der Kern -/

theorem pow_card (H : CentralCyclic h t π) : t ^ (2 ^ h : ℕ) = 1 := by
  rw [← H.order]
  exact pow_orderOf_eq_one t

theorem exists_pow (H : CentralCyclic h t π) {g : G} (hg : π g = 1) :
    ∃ n : ℕ, g = t ^ n := by
  have hm : g ∈ Subgroup.zpowers t := by
    rw [← H.ker]
    exact MonoidHom.mem_ker.2 hg
  exact exists_nat_pow (N := 2 ^ h) (Nat.two_pow_pos h) H.pow_card hm

theorem map_t_pow (H : CentralCyclic h t π) (n : ℕ) : π (t ^ n) = 1 := by
  have ht : t ∈ π.ker := by
    rw [H.ker]
    exact Subgroup.mem_zpowers t
  rw [map_pow, MonoidHom.mem_ker.1 ht, one_pow]

/-- Elemente des Kerns sind zentral. -/
theorem comm_of_ker (H : CentralCyclic h t π) {g : G} (hg : π g = 1) (x : G) :
    x * g = g * x := by
  obtain ⟨n, rfl⟩ := H.exists_pow hg
  exact Subgroup.mem_center_iff.1 (pow_mem H.central n) x

/-- Zwei Lifts desselben Vektors unterscheiden sich um eine Potenz von t. -/
theorem exists_mul_pow (H : CentralCyclic h t π) {x y : G} (e : π x = π y) :
    ∃ n : ℕ, x = y * t ^ n := by
  have hk : π (y⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, e, inv_mul_cancel]
  obtain ⟨n, hn⟩ := H.exists_pow hk
  exact ⟨n, by rw [← hn, mul_inv_cancel_left]⟩

/-! ### Die zentrale Involution -/

theorem two_pow_pred (H : CentralCyclic h t π) : (2 : ℕ) ^ (h - 1) * 2 = 2 ^ h := by
  have e : h - 1 + 1 = h := by
    have := H.two_le
    omega
  rw [← pow_succ, e]

theorem invol_sq (H : CentralCyclic h t π) : (t ^ (2 ^ (h - 1) : ℕ)) ^ 2 = 1 := by
  rw [← pow_mul t, H.two_pow_pred, H.pow_card]

theorem invol_ne_one (H : CentralCyclic h t π) : t ^ (2 ^ (h - 1) : ℕ) ≠ 1 := by
  intro e
  have h1 := orderOf_dvd_of_pow_eq_one e
  rw [H.order] at h1
  have h2 := Nat.le_of_dvd (Nat.two_pow_pos (h - 1)) h1
  have h3 := H.two_pow_pred
  have h4 := Nat.two_pow_pos (h - 1)
  omega

theorem zeta_natCast (H : CentralCyclic h t π) (m : ℕ) :
    zeta h t (m : F) = (t ^ (2 ^ (h - 1) : ℕ)) ^ m := by
  have e : (t ^ (2 ^ (h - 1) : ℕ)) ^ (2 * (m / 2) + m % 2)
      = (t ^ (2 ^ (h - 1) : ℕ)) ^ (m % 2) := by
    rw [pow_add, pow_mul (t ^ (2 ^ (h - 1) : ℕ)) 2 (m / 2), H.invol_sq, one_pow, one_mul]
  rw [Nat.div_add_mod] at e
  rw [zeta, val_natCast_bit]
  exact e.symm

theorem zeta_add (H : CentralCyclic h t π) (a b : F) :
    zeta h t (a + b) = zeta h t a * zeta h t b := by
  have e : a + b = ((a.val + b.val : ℕ) : F) := by
    rw [Nat.cast_add, natCast_val_bit, natCast_val_bit]
  rw [e]
  exact (H.zeta_natCast _).trans (pow_add _ _ _)

/-- Das Bit einer Potenz der zentralen Involution ist eindeutig. -/
theorem zeta_injective (H : CentralCyclic h t π) {a b : F}
    (e : zeta h t a = zeta h t b) : a = b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
  · rfl
  · rw [zeta_zero, zeta_one] at e
    exact absurd e.symm H.invol_ne_one
  · rw [zeta_zero, zeta_one] at e
    exact absurd e H.invol_ne_one
  · rfl

/-- Jedes Kernelement mit Quadrat 1 ist eine Potenz der zentralen Involution. -/
theorem exists_zeta_of_sq (H : CentralCyclic h t π) {g : G} (hg : π g = 1)
    (h2 : g ^ 2 = 1) : ∃ a : F, g = zeta h t a := by
  obtain ⟨n, hn⟩ := H.exists_pow hg
  rw [hn, ← pow_mul t] at h2
  have hd := orderOf_dvd_of_pow_eq_one h2
  rw [H.order, ← H.two_pow_pred] at hd
  have hd' : 2 ^ (h - 1) ∣ n := Nat.dvd_of_mul_dvd_mul_right Nat.zero_lt_two hd
  obtain ⟨m, hm⟩ := hd'
  refine ⟨(m : F), ?_⟩
  rw [H.zeta_natCast, hn, hm]
  exact pow_mul t _ _

/-! ### Kommutatoren -/

theorem commutator_mul_left (H : CentralCyclic h t π) (x y w : G) :
    ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
  have hc : x * ⁅y, w⁆ = ⁅y, w⁆ * x := H.comm_of_ker (map_bracket π y w) x
  calc ⁅x * y, w⁆ = (x * ⁅y, w⁆) * (w * x⁻¹ * w⁻¹) := by
        simp [commutatorElement_def, mul_assoc]
    _ = ⁅y, w⁆ * ⁅x, w⁆ := by
        rw [hc]
        simp [commutatorElement_def, mul_assoc]
    _ = ⁅x, w⁆ * ⁅y, w⁆ := H.comm_of_ker (map_bracket π x w) _

theorem commutator_ker_left (H : CentralCyclic h t π) {g : G} (hg : π g = 1) (w : G) :
    ⁅g, w⁆ = 1 := by
  rw [commutatorElement_def, ← H.comm_of_ker hg w, mul_inv_cancel_right, mul_inv_cancel]

/-- Wegen [x,y]² = [x²,y] haben Kommutatoren das Quadrat 1. -/
theorem commutator_sq (H : CentralCyclic h t π) (x y : G) : ⁅x, y⁆ ^ 2 = 1 := by
  have hx : π (x * x) = 1 := by
    rw [← pow_two]
    exact map_square π x
  have e : ⁅x * x, y⁆ = 1 := H.commutator_ker_left hx y
  rw [pow_two, ← H.commutator_mul_left, e]

theorem commutator_symm (H : CentralCyclic h t π) (x y : G) : ⁅y, x⁆ = ⁅x, y⁆ := by
  have e : ⁅y, x⁆ * ⁅x, y⁆ = 1 := by
    simp [commutatorElement_def, mul_assoc]
  have e2 := H.commutator_sq x y
  rw [pow_two] at e2
  exact mul_right_cancel (e.trans e2.symm)

theorem commutator_congr_left (H : CentralCyclic h t π) {x x' : G} (hx : π x = π x')
    (y : G) : ⁅x, y⁆ = ⁅x', y⁆ := by
  obtain ⟨n, hn⟩ := H.exists_mul_pow hx
  rw [hn, H.commutator_mul_left, H.commutator_ker_left (H.map_t_pow n), mul_one]

/-- Kommutatoren hängen nur von den Bildern unter π ab. -/
theorem commutator_congr (H : CentralCyclic h t π) {x x' y y' : G}
    (hx : π x = π x') (hy : π y = π y') : ⁅x, y⁆ = ⁅x', y'⁆ :=
  calc ⁅x, y⁆ = ⁅x', y⁆ := H.commutator_congr_left hx y
    _ = ⁅y, x'⁆ := H.commutator_symm y x'
    _ = ⁅y', x'⁆ := H.commutator_congr_left hy x'
    _ = ⁅x', y'⁆ := H.commutator_symm x' y'

theorem exists_commBit (H : CentralCyclic h t π) (x y : G) :
    ∃ a : F, ⁅x, y⁆ = zeta h t a :=
  H.exists_zeta_of_sq (map_bracket π x y) (H.commutator_sq x y)

/-- Das Bit eines Kommutators. -/
noncomputable def commBit (H : CentralCyclic h t π) (x y : G) : F :=
  (H.exists_commBit x y).choose

theorem commBit_spec (H : CentralCyclic h t π) (x y : G) :
    ⁅x, y⁆ = zeta h t (H.commBit x y) :=
  (H.exists_commBit x y).choose_spec

theorem commBit_eq (H : CentralCyclic h t π) {x y : G} {a : F}
    (e : ⁅x, y⁆ = zeta h t a) : H.commBit x y = a :=
  H.zeta_injective ((H.commBit_spec x y).symm.trans e)

theorem commBit_congr (H : CentralCyclic h t π) {x x' y y' : G}
    (hx : π x = π x') (hy : π y = π y') : H.commBit x y = H.commBit x' y' :=
  H.commBit_eq ((H.commutator_congr hx hy).trans (H.commBit_spec x' y'))

theorem commBit_mul_left (H : CentralCyclic h t π) (x y w : G) :
    H.commBit (x * y) w = H.commBit x w + H.commBit y w := by
  apply H.commBit_eq
  rw [H.commutator_mul_left, H.zeta_add, ← H.commBit_spec x w, ← H.commBit_spec y w]

theorem commBit_symm (H : CentralCyclic h t π) (x y : G) :
    H.commBit x y = H.commBit y x :=
  H.commBit_eq ((H.commutator_symm y x).trans (H.commBit_spec y x))

theorem commBit_self (H : CentralCyclic h t π) (x : G) : H.commBit x x = 0 := by
  apply H.commBit_eq
  rw [commutatorElement_self, zeta_zero]

/-! ### Quadrate -/

theorem exists_sq (H : CentralCyclic h t π) (x : G) : ∃ n : ℕ, x ^ 2 = t ^ n :=
  H.exists_pow (map_square π x)

/-- Die Parität des Exponenten eines Quadrats. -/
noncomputable def sqBit (H : CentralCyclic h t π) (x : G) : F :=
  (((H.exists_sq x).choose : ℕ) : F)

theorem sqBit_eq (H : CentralCyclic h t π) {x : G} {n : ℕ} (e : x ^ 2 = t ^ n) :
    H.sqBit x = (n : F) := by
  have hh : 1 ≤ h := by
    have := H.two_le
    omega
  exact natCast_bit_eq_of_pow_eq hh H.order ((H.exists_sq x).choose_spec.symm.trans e)

theorem mul_sq (H : CentralCyclic h t π) (x y : G) :
    (x * y) ^ 2 = ⁅y, x⁆ * (x ^ 2 * y ^ 2) := by
  have hc : x * ⁅y, x⁆ = ⁅y, x⁆ * x := H.comm_of_ker (map_bracket π y x) x
  calc (x * y) ^ 2 = (x * ⁅y, x⁆) * (x * y * y) := by
        simp [commutatorElement_def, pow_two, mul_assoc]
    _ = ⁅y, x⁆ * (x ^ 2 * y ^ 2) := by
        rw [hc]
        simp only [pow_two, mul_assoc]

/-- Kommutatoren sind gerade Potenzen von t, daher ist die Parität additiv. -/
theorem sqBit_mul (H : CentralCyclic h t π) (x y : G) :
    H.sqBit (x * y) = H.sqBit x + H.sqBit y := by
  obtain ⟨m, hm⟩ := H.exists_sq x
  obtain ⟨n, hn⟩ := H.exists_sq y
  obtain ⟨a, ha⟩ := H.exists_commBit y x
  have e : (x * y) ^ 2 = t ^ (2 ^ (h - 1) * a.val + (m + n)) := by
    rw [H.mul_sq, ha, hm, hn, zeta, pow_add t, pow_add t, pow_mul t]
  have hp : (2 : ℕ) ^ (h - 1) = 2 * 2 ^ (h - 2) := by
    have e1 : h - 1 = h - 2 + 1 := by
      have := H.two_le
      omega
    rw [e1, pow_succ]
    exact Nat.mul_comm _ _
  rw [H.sqBit_eq e, H.sqBit_eq hm, H.sqBit_eq hn, hp, Nat.mul_assoc, Nat.cast_add,
    natCast_two_mul, zero_add, Nat.cast_add]

theorem sqBit_t_pow (H : CentralCyclic h t π) (n : ℕ) : H.sqBit (t ^ n) = 0 := by
  have e : (t ^ n) ^ 2 = t ^ (2 * n) := by
    rw [Nat.mul_comm 2 n]
    exact (pow_mul t n 2).symm
  exact (H.sqBit_eq e).trans (natCast_two_mul n)

theorem sqBit_congr (H : CentralCyclic h t π) {x y : G} (e : π x = π y) :
    H.sqBit x = H.sqBit y := by
  obtain ⟨n, hn⟩ := H.exists_mul_pow e
  rw [hn, H.sqBit_mul, H.sqBit_t_pow, add_zero]

theorem sqBit_root (H : CentralCyclic h t π) {x : G} (hx : x ^ 2 = t) :
    H.sqBit x = 1 := by
  have e : x ^ 2 = t ^ 1 := by rw [hx, pow_one]
  exact (H.sqBit_eq e).trans Nat.cast_one

/-! ### Abstieg auf den Vektorraum -/

/-- Ein gewählter Lift eines Vektors. -/
noncomputable def lift (H : CentralCyclic h t π) (v : Vec d) : G :=
  Function.surjInv H.onto (Multiplicative.ofAdd v)

theorem map_lift (H : CentralCyclic h t π) (v : Vec d) :
    π (H.lift v) = Multiplicative.ofAdd v :=
  Function.surjInv_eq H.onto _

theorem map_lift_add (H : CentralCyclic h t π) (u v : Vec d) :
    π (H.lift (u + v)) = π (H.lift u * H.lift v) := by
  rw [map_mul, H.map_lift (u + v), H.map_lift u, H.map_lift v, ofAdd_add]

theorem map_lift_toAdd (H : CentralCyclic h t π) (x : G) :
    π (H.lift (π x).toAdd) = π x := by
  rw [H.map_lift, ofAdd_toAdd]

/-- Die Quadratparität als Funktion auf dem Vektorraum. -/
noncomputable def sqVec (H : CentralCyclic h t π) (v : Vec d) : F :=
  H.sqBit (H.lift v)

theorem sqVec_add (H : CentralCyclic h t π) (u v : Vec d) :
    H.sqVec (u + v) = H.sqVec u + H.sqVec v :=
  (H.sqBit_congr (H.map_lift_add u v)).trans (H.sqBit_mul _ _)

theorem sqVec_zero (H : CentralCyclic h t π) : H.sqVec 0 = 0 := by
  have e := H.sqVec_add 0 0
  rw [add_zero] at e
  exact e.trans (bit_add_self _)

theorem sqVec_smul (H : CentralCyclic h t π) (a : F) (v : Vec d) :
    H.sqVec (a • v) = a • H.sqVec v := by
  rcases bit_cases a with rfl | rfl
  · simp only [zero_smul, H.sqVec_zero]
  · simp only [one_smul]

/-- Die Quadratparität als lineare Abbildung. -/
noncomputable def sqLinear (H : CentralCyclic h t π) : Vec d →ₗ[F] F where
  toFun := H.sqVec
  map_add' := H.sqVec_add
  map_smul' := H.sqVec_smul

theorem sqLinear_apply (H : CentralCyclic h t π) (v : Vec d) :
    H.sqLinear v = H.sqBit (H.lift v) := rfl

theorem sqLinear_map (H : CentralCyclic h t π) (x : G) :
    H.sqLinear (π x).toAdd = H.sqBit x :=
  (H.sqLinear_apply _).trans (H.sqBit_congr (H.map_lift_toAdd x))

theorem sqLinear_ne_zero (H : CentralCyclic h t π) (hs : ∃ x : G, x ^ 2 = t) :
    H.sqLinear ≠ 0 := by
  intro e
  obtain ⟨x, hx⟩ := hs
  have e1 := H.sqLinear_map x
  rw [e, LinearMap.zero_apply, H.sqBit_root hx] at e1
  exact absurd e1 (by decide)

theorem exists_square_exponent (H : CentralCyclic h t π) (x : G) :
    ∃ i : ℕ, x ^ 2 = t ^ (2 * i + (H.sqLinear (π x).toAdd).val) := by
  obtain ⟨n, hn⟩ := H.exists_sq x
  refine ⟨n / 2, ?_⟩
  rw [H.sqLinear_map, H.sqBit_eq hn, val_natCast_bit, hn, Nat.div_add_mod]

/-- Die Kommutatorpaarung auf dem Vektorraum. -/
noncomputable def commVec (H : CentralCyclic h t π) (u v : Vec d) : F :=
  H.commBit (H.lift u) (H.lift v)

theorem commVec_add (H : CentralCyclic h t π) (u v w : Vec d) :
    H.commVec (u + v) w = H.commVec u w + H.commVec v w :=
  (H.commBit_congr (H.map_lift_add u v) rfl).trans (H.commBit_mul_left _ _ _)

theorem commVec_symm (H : CentralCyclic h t π) (u v : Vec d) :
    H.commVec u v = H.commVec v u :=
  H.commBit_symm _ _

theorem commVec_self (H : CentralCyclic h t π) (v : Vec d) : H.commVec v v = 0 :=
  H.commBit_self _

theorem commVec_map (H : CentralCyclic h t π) (x y : G) :
    H.commVec (π x).toAdd (π y).toAdd = H.commBit x y :=
  H.commBit_congr (H.map_lift_toAdd x) (H.map_lift_toAdd y)

theorem commutator_eq (H : CentralCyclic h t π) (x y : G) :
    ⁅x, y⁆ = zeta h t (H.commVec (π x).toAdd (π y).toAdd) := by
  rw [H.commVec_map]
  exact H.commBit_spec x y

/-! ### Die markierten Daten -/

/-- Die aus der Erweiterung gewonnenen markierten Daten. -/
noncomputable def marked (H : CentralCyclic h t π) (hs : ∃ x : G, x ^ 2 = t) :
    Marked d where
  l := H.sqLinear
  ne := H.sqLinear_ne_zero hs
  b := H.commVec
  add := H.commVec_add
  symm := H.commVec_symm
  alt := H.commVec_self

theorem hasMarked {d h : ℕ} {G : Type} [Group G] {t : G}
    {π : G →* Multiplicative (Vec d)} (H : CentralCyclic h t π)
    (hs : ∃ x : G, x ^ 2 = t) : HasMarked (H.marked hs) h t π where
  onto := H.onto
  ker := H.ker
  order := H.order
  central := H.central
  squares := fun x => H.exists_square_exponent x
  bracket := fun x y => H.commutator_eq x y

end CentralCyclic

/-- Hauptsatz: Jede solche zentrale Erweiterung trägt markierte Daten.
Die Endlichkeit von G wird nicht als eigene Voraussetzung benötigt,
denn sie folgt bereits aus der Endlichkeit von Kern und Bild. -/
theorem exists_marked {d h : ℕ} {G : Type} [Group G] (t : G)
    (π : G →* Multiplicative (Vec d)) (hh : 2 ≤ h)
    (onto : Function.Surjective π) (ker : π.ker = Subgroup.zpowers t)
    (order : orderOf t = 2 ^ h) (central : t ∈ Subgroup.center G)
    (root : ∃ x : G, x ^ 2 = t) :
    ∃ p : Marked d, HasMarked p h t π := by
  have H : CentralCyclic h t π := ⟨hh, onto, ker, order, central⟩
  exact ⟨H.marked root, H.hasMarked root⟩

end Gruppen2048.MarkedExtract
