module

public import Gruppen2048.CyclicAction

/-!
# Die quadratische Funktion auf H/P₁

Für invertierendes y ist δᵧ(u) = u · yuy⁻¹ auf H konstant modulo P₁.
Das Bild besteht aus 1 und der eindeutigen Involution z von P₁.
In dieser Identifikation ist die Polarform von δᵧ gerade der Kommutator.
-/

@[expose] public section

namespace Gruppen2048.CyclicAction

open scoped commutatorElement

variable {G : Type} [Group G] {h : ℕ} {u v y z : G}

/-- Die eindeutige Involution in P₁ und die zugehörige Zweiertorsion. -/
structure Involution (z : G) : Prop where
  mem : z ∈ series G 1
  ne : z ≠ 1
  sq : z ^ 2 = 1
  classify : ∀ a ∈ series G 1, a ^ 2 = 1 → a = 1 ∨ a = z

theorem exists_involution [Finite G] (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h) :
    ∃ z : G, Involution z := by
  obtain ⟨x, hx⟩ := exists_generator hc hcard hh
  let t := x ^ 2
  let n := 2 ^ (h-1)
  have hn : 0 < n := Nat.two_pow_pos _
  have ho : orderOf t = n * 2 := by
    rw [← Nat.card_zpowers, hx, hcard, show n * 2 = 2 ^ h by
      unfold n; rw [← pow_succ, Nat.sub_add_cancel hh]]
  have hs : (t ^ n) ^ 2 = 1 := by rw [← pow_mul, ← ho, pow_orderOf_eq_one]
  refine ⟨t ^ n, (series G 1).pow_mem (square_mem x) n, ?_, hs, ?_⟩
  · intro he
    have := orderOf_le_of_pow_eq_one hn he
    omega
  · intro a ha he
    obtain ⟨m, rfl⟩ := pow_of_mem hx ha
    change (t ^ m) ^ 2 = 1 at he
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho] at he
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) he
    change t ^ (n * k) = 1 ∨ t ^ (n * k) = t ^ n
    rw [pow_mul, ← Nat.mod_add_div k 2, pow_add, pow_mul, hs, one_pow, mul_one]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · exact Or.inl (by rw [hk, pow_zero])
    · exact Or.inr (by rw [hk, pow_one])

theorem Involution.central (hz : Involution z) : z ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  have ha : MulAut.conj x z ∈ series G 1 := Subgroup.Normal.conj_mem _ hz.mem _
  have hs : (MulAut.conj x z) ^ 2 = 1 := by rw [← map_pow, hz.sq, map_one]
  rcases hz.classify _ ha hs with he | he
  · exact (hz.ne ((MulAut.conj x).injective (he.trans (map_one _).symm))).elim
  · exact mul_inv_eq_iff_eq_mul.mp he

theorem Involution.unique (hz : Involution z) (hu : Involution u) : u = z :=
  (hz.classify u hu.mem hu.sq).resolve_left hu.ne

open scoped Classical in
noncomputable def bit (u : G) : ZMod 2 := if u = 1 then 0 else 1

@[simp] theorem bit_one : bit (1 : G) = 0 := by simp [bit]

theorem Involution.pow_bit (hz : Involution z) (hu : u = 1 ∨ u = z) :
    z ^ (bit u).val = u := by
  rcases hu with rfl | rfl <;> simp [bit, hz.ne, show (1 : ZMod 2).val = 1 from rfl]

theorem Involution.bit_pow (hz : Involution z) (a : ZMod 2) :
    bit (z ^ a.val) = a := by
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide +kernel) a with rfl | rfl <;>
    simp [bit, hz.ne, show (1 : ZMod 2).val = 1 from rfl]

theorem Involution.bit_mul (hz : Involution z) (hu : u = 1 ∨ u = z) (hv : v = 1 ∨ v = z) :
    bit (u * v) = bit u + bit v := by
  rcases hu with rfl | rfl
  · simp
  rcases hv with rfl | rfl
  · simp
  rw [← _root_.sq, hz.sq, bit_one, bit, ite_eq_right hz.ne]
  decide

theorem Involution.mul (hz : Involution z) (hu : u = 1 ∨ u = z) (hv : v = 1 ∨ v = z) :
    u * v = 1 ∨ u * v = z := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [← _root_.sq, hz.sq]

def Inverts (y : G) : Prop := ∀ a ∈ series G 1, MulAut.conj y a = a⁻¹

theorem inverts [Finite G] (hc : IsCyclic (series G 1))
    (hcard : Nat.card (series G 1) = 2 ^ h) (hh : 0 < h) (hy : y ∉ H G) :
    Inverts y := (fixes_or_inverts hc hcard hh y).resolve_left hy

theorem Inverts.mul_left (hy : Inverts y) (hv : v ∈ H G) : Inverts (v * y) := by
  intro a ha
  rw [map_mul, MulAut.mul_apply, hy _ ha, map_inv, mem_H_iff_fix.mp hv _ ha]

theorem Inverts.square (hy : Inverts y) (hz : Involution z) : y ^ 2 = 1 ∨ y ^ 2 = z := by
  apply hz.classify _ (square_mem y)
  have he : MulAut.conj y (y ^ 2) = y ^ 2 := ((Commute.refl y).pow_right 2).mul_inv_cancel
  rw [sq (y ^ 2)]
  exact eq_inv_iff_mul_eq_one.mp (he.symm.trans (hy _ (square_mem y)))

def delta (y u : G) := u * MulAut.conj y u

theorem conj_eq_delta (y u : G) : MulAut.conj y u = u⁻¹ * delta y u :=
  (inv_mul_cancel_left _ _).symm

theorem delta_mem (y : G) (hu : u ∈ H G) : delta y u ∈ series G 1 := by
  rw [delta, conj_eq_commutatorElement_mul, ← mul_assoc, (mem_H_iff.mp hu _ (comm_mem y u)).eq,
    mul_assoc, ← sq]
  exact (series G 1).mul_mem (comm_mem _ _) (square_mem _)

theorem Inverts.delta_values (hy : Inverts y) (hz : Involution z) (hu : u ∈ H G) :
    delta y u = 1 ∨ delta y u = z := by
  apply hz.classify _ (delta_mem _ hu)
  have hc : Commute u (MulAut.conj y u) := by
    rw [conj_eq_commutatorElement_mul]
    exact (mem_H_iff.mp hu _ (comm_mem y u)).mul_right (Commute.refl _)
  rw [delta, hc.mul_pow, ← map_pow, hy _ (square_mem u), mul_inv_cancel]

theorem comm_values (hz : Involution z) (hu : u ∈ H G) (hv : v ∈ H G) :
    ⁅u, v⁆ = 1 ∨ ⁅u, v⁆ = z := by
  apply hz.classify _ (comm_mem u v)
  rw [(mem_H_iff.mp hu _ (comm_mem u v)).commutatorElement_pow_left]
  exact (mem_H_iff.mp hv _ (square_mem u)).symm.commutator_eq

theorem delta_mul (y : G) (hu : u ∈ H G) (hv : v ∈ H G) :
    delta y (u * v) = ⁅u, v⁆ * (delta y u * delta y v) := by
  have hd := mem_H_iff.mp hv _ (delta_mem y hu)
  calc
    delta y (u * v) = u * v * (u⁻¹ * delta y u * MulAut.conj y v) := by
      rw [delta, map_mul, conj_eq_delta y u]
    _ = ⁅u, v⁆ * (v * (delta y u * MulAut.conj y v)) := by
      simp [commutatorElement_def, mul_assoc]
    _ = _ := by rw [hd.left_comm]; rfl

/-- Der Quotient wird hier multiplikativ geschrieben. -/
abbrev K (G : Type) [Group G] := (H G) ⧸ A G

abbrev bar (G : Type) [Group G] : H G →* K G := QuotientGroup.mk' (A G)

theorem bar_surjective : Function.Surjective (bar G) := QuotientGroup.mk'_surjective _

theorem bar_square (x : K G) : x ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := bar_surjective x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (square_mem u.val)

theorem bar_comm (x y : K G) : x * y = y * x := by
  obtain ⟨u, rfl⟩ := bar_surjective x
  obtain ⟨v, rfl⟩ := bar_surjective y
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (comm_mem u.val v.val)

theorem delta_congr (hy : Inverts y) (a b : H G) (hab : a⁻¹ * b ∈ A G) :
    delta y a.val = delta y b.val := by
  let c := a⁻¹ * b
  have hc : c.val ∈ series G 1 := hab
  have he : a.val * c.val = b.val := congrArg Subtype.val (mul_inv_cancel_left a b)
  have hd : delta y c.val = 1 := by rw [delta, hy _ hc, mul_inv_cancel]
  rw [← he, delta_mul y a.property c.property, hd, mul_one,
    (mem_H_iff.mp a.property _ hc).commutator_eq, one_mul]

/-- Die zu y gehörige Funktion auf dem Quotienten. -/
noncomputable def q (hy : Inverts y) : K G → ZMod 2 :=
  Quotient.lift (fun u : H G => bit (delta y u.val))
    (fun a b hab => congrArg bit (delta_congr hy a b (QuotientGroup.leftRel_apply.mp hab)))

theorem q_bar (hy : Inverts y) (a : H G) :
    q hy (bar G a) = bit (delta y a.val) := rfl

theorem q_one (hy : Inverts y) : q hy 1 = 0 := by
  rw [← map_one (bar G), q_bar]
  simp [delta]

/-- Die Konjugationsformel definiert q bereits eindeutig. -/
theorem conjugation (hy : Inverts y) (hz : Involution z) (u : H G) :
    MulAut.conj y u.val = u.val⁻¹ * z ^ (q hy (bar G u)).val := by
  rw [q_bar, hz.pow_bit (hy.delta_values hz u.property)]
  exact conj_eq_delta _ _

theorem q_unique (hy : Inverts y) (hz : Involution z) (f : K G → ZMod 2)
    (hf : ∀ u : H G, MulAut.conj y u.val = u.val⁻¹ * z ^ (f (bar G u)).val) : f = q hy := by
  funext x
  obtain ⟨u, rfl⟩ := bar_surjective x
  rw [q_bar, delta, hf, mul_inv_cancel_left, hz.bit_pow]

/-- Polarform in multiplikativer Schreibweise des Arguments. -/
noncomputable def polar (hy : Inverts y) (a b : K G) : ZMod 2 :=
  q hy (a * b) - q hy a - q hy b

theorem polar_bar (hy : Inverts y) (hz : Involution z) (a b : H G) :
    polar hy (bar G a) (bar G b) = bit ⁅a.val, b.val⁆ := by
  have ha := hy.delta_values hz a.property
  have hb := hy.delta_values hz b.property
  rw [polar, ← map_mul, q_bar, q_bar, q_bar, Subgroup.coe_mul, delta_mul y a.property b.property,
    hz.bit_mul (comm_values hz a.property b.property) (hz.mul ha hb), hz.bit_mul ha hb,
    add_comm (bit (delta y a.val)), ← add_assoc, add_sub_cancel_right, add_sub_cancel_right]

theorem comm_eq_polar (hy : Inverts y) (hz : Involution z) (a b : H G) :
    ⁅a.val, b.val⁆ = z ^ (polar hy (bar G a) (bar G b)).val := by
  rw [polar_bar hy hz, hz.pow_bit (comm_values hz a.property b.property)]

theorem polar_symmetric (hy : Inverts y) (a b : K G) : polar hy a b = polar hy b a := by
  rw [polar, polar, bar_comm, sub_right_comm]

theorem polar_self (hy : Inverts y) (hz : Involution z) (a : K G) : polar hy a a = 0 := by
  obtain ⟨x, rfl⟩ := bar_surjective a
  rw [polar_bar hy hz, commutatorElement_self, bit_one]

theorem polar_mul_left (hy : Inverts y) (hz : Involution z) (a b c : K G) :
    polar hy (a * b) c = polar hy a c + polar hy b c := by
  obtain ⟨x, rfl⟩ := bar_surjective a
  obtain ⟨w, rfl⟩ := bar_surjective b
  obtain ⟨t, rfl⟩ := bar_surjective c
  rw [← map_mul, polar_bar hy hz, polar_bar hy hz, polar_bar hy hz, Subgroup.coe_mul,
    commutatorElement_mul_left_eq_conj_mul,
    (mem_H_iff.mp x.property _ (comm_mem _ _)).mul_inv_cancel,
    hz.bit_mul (comm_values hz w.property t.property) (comm_values hz x.property t.property),
    add_comm]

theorem polar_mul_right (hy : Inverts y) (hz : Involution z) (a b c : K G) :
    polar hy a (b * c) = polar hy a b + polar hy a c := by
  rw [polar_symmetric hy a, polar_mul_left hy hz, polar_symmetric hy b, polar_symmetric hy c]

/-- Der konstante Term des affinen Polynoms beschreibt das Quadrat des
invertierenden Nebenklassenvertreters. -/
noncomputable def epsilon (y : G) := bit (y ^ 2)

theorem square_eq_epsilon (hy : Inverts y) (hz : Involution z) :
    y ^ 2 = z ^ (epsilon y).val := (hz.pow_bit (hy.square hz)).symm

theorem square_shift (v y : G) : (v * y) ^ 2 = delta y v * y ^ 2 := by
  simp [delta, sq, mul_assoc]

theorem epsilon_shift (hy : Inverts y) (hz : Involution z) (v : H G) :
    epsilon (v.val * y) = epsilon y + q hy (bar G v) := by
  rw [epsilon, square_shift, hz.bit_mul (hy.delta_values hz v.property) (hy.square hz), add_comm]
  rfl

theorem delta_shift (y : G) (hu : u ∈ H G) (hv : v ∈ H G) :
    delta (v * y) u = ⁅u, v⁆ * delta y u := by
  have hd := mem_H_iff.mp hv _ (delta_mem y hu)
  calc
    delta (v * y) u = u * (v * (u⁻¹ * delta y u) * v⁻¹) := by
      rw [delta, map_mul, MulAut.mul_apply, conj_eq_delta y u, MulAut.conj_apply]
    _ = _ := by simp only [commutatorElement_def, mul_assoc, hd.inv_left.eq.symm]

theorem q_shift (hy : Inverts y) (hz : Involution z) (v : H G) (a : K G) :
    q (hy.mul_left v.property) a = q hy a + polar hy (bar G v) a := by
  obtain ⟨u, rfl⟩ := bar_surjective a
  rw [q_bar, q_bar, delta_shift y u.property v.property,
    hz.bit_mul (comm_values hz u.property v.property) (hy.delta_values hz u.property),
    polar_symmetric, polar_bar hy hz, add_comm]

/-- Der Wechsel zu v y bewirkt genau eine Translation des Polynoms q + ε. -/
theorem affine_shift (hy : Inverts y) (hz : Involution z) (v : H G) (a : K G) :
    q (hy.mul_left v.property) a + epsilon (v.val * y) =
      q hy (bar G v * a) + epsilon y := by
  rw [q_shift hy hz, epsilon_shift hy hz, polar, add_comm (q hy a),
    sub_add_cancel, add_comm (epsilon y), ← add_assoc, sub_add_cancel]

end Gruppen2048.CyclicAction
