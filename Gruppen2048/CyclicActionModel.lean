module

public import Gruppen2048.CyclicActionForm
public import Gruppen2048.DoubleCover
public import Gruppen2048.CyclicActionMarked
public import Gruppen2048.Scalar

/-!
# Realisierung eines quadratischen Datensatzes über einer zentralen Gruppe

Aus einer markierten Gruppe D und einer quadratischen Verfeinerung ihrer
Kommutatorform entsteht eine involutive Konjugation auf D. Die Erweiterung
um einen Vertreter y genügt den Relationen y² = z^ε und
y u y⁻¹ = u⁻¹ z^q(πu), wobei z die Involution in der zyklischen Untergruppe
der Ordnung 2^h bezeichnet.
-/

@[expose] public section

namespace Gruppen2048.Binary.CyclicModel

open scoped commutatorElement

structure Data (D : Type) [Group D] (d h : ℕ) where
  p : Marked d
  q : Scalar d
  eps : F
  t : D
  π : D →* Multiplicative (Vec d)
  marked : HasMarked p h t π
  hh : 2 ≤ h
  compatible : p.b = Binary.polar q.val

namespace Data

variable {D : Type} [Group D] {d h : ℕ} (r : Data D d h)

/-- Die Involution in der zyklischen Untergruppe. -/
def z : D := r.t ^ (2 ^ (h-1) : ℕ)

theorem z_sq : r.z ^ 2 = 1 := by
  have hh := r.hh
  rw [z, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h),
    ← r.marked.order, pow_orderOf_eq_one]

theorem z_ne : r.z ≠ 1 := by
  intro he
  have hh := r.hh
  have ho := orderOf_le_of_pow_eq_one (Nat.two_pow_pos _) he
  rw [r.marked.order] at ho
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : h-1 < h)).not_ge ho

theorem z_central : r.z ∈ Subgroup.center D :=
  (Subgroup.center D).pow_mem r.marked.central _

theorem π_t : r.π r.t = 1 := by
  rw [← MonoidHom.mem_ker, r.marked.ker]
  exact Subgroup.mem_zpowers _

theorem π_z : r.π r.z = 1 := by rw [z, map_pow, r.π_t, one_pow]

theorem z_pow_add (a b : F) : r.z ^ (a+b).val = r.z ^ a.val * r.z ^ b.val := by
  have hb : ∀ a : F, a = 0 ∨ a = 1 := by decide +kernel
  rcases hb a with rfl | rfl <;> rcases hb b with rfl | rfl <;>
    simp [show (1 : F) + 1 = 0 by decide, show (1 : F).val = 1 from rfl, ← sq, r.z_sq]

def value (x : D) : F := r.q.val (r.π x).toAdd

theorem value_mul (x y : D) :
    r.z ^ (r.value (x * y)).val = ⁅x, y⁆ * (r.z ^ (r.value x).val * r.z ^ (r.value y).val) := by
  have he : r.p.b (r.π x).toAdd (r.π y).toAdd = r.value (x*y) - r.value x - r.value y := by
    rw [r.compatible, value, map_mul]
    rfl
  rw [r.marked.bracket, he]
  change _ = r.z ^ _ * _
  rw [← r.z_pow_add, ← r.z_pow_add, add_comm (r.value x), ← add_assoc,
    sub_add_cancel, sub_add_cancel]

def action (x : D) : D := x⁻¹ * r.z ^ (r.value x).val

theorem action_mul (x y : D) : r.action (x*y) = r.action x * r.action y := by
  have he : (x * y)⁻¹ * ⁅x, y⁆ = (y * x)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    simp [commutatorElement_def, mul_assoc]
  have hc : Commute y⁻¹ (r.z ^ (r.value x).val) :=
    Subgroup.mem_center_iff.mp ((Subgroup.center D).pow_mem r.z_central _) _
  rw [action, action, action, r.value_mul, ← mul_assoc, he, mul_inv_rev, mul_assoc, hc.left_comm,
    ← mul_assoc]

theorem π_action (x : D) : r.π (r.action x) = r.π x := by
  rw [action, map_mul, map_inv, map_pow, r.π_z, one_pow, mul_one]
  change -(r.π x).toAdd = (r.π x).toAdd
  funext i
  exact ZMod.neg_eq_self_mod_two _

theorem action_action (x : D) : r.action (r.action x) = x := by
  have he : r.value (r.action x) = r.value x := by rw [value, r.π_action]; rfl
  have hc : Commute x (r.z ^ (r.value x).val) :=
    Subgroup.mem_center_iff.mp ((Subgroup.center D).pow_mem r.z_central _) _
  rw [action, he, action, mul_inv_rev, inv_inv, ← hc.inv_right.eq, inv_mul_cancel_right]

/-- Der Automorphismus, durch den der neue Erzeuger operiert. -/
def tau : D ≃* D where
  toFun := r.action
  invFun := r.action
  left_inv := r.action_action
  right_inv := r.action_action
  map_mul' := r.action_mul

theorem tau_tau (x : D) : r.tau (r.tau x) = x := r.action_action x

theorem tau_ker {x : D} (hx : x ∈ r.π.ker) : r.tau x = x⁻¹ := by
  change r.action x = _
  rw [action, value, MonoidHom.mem_ker.mp hx]
  change x⁻¹ * r.z ^ (r.q.val 0).val = x⁻¹
  rw [r.q.property.1, ZMod.val_zero, pow_zero, mul_one]

theorem tau_t : r.tau r.t = r.t⁻¹ := r.tau_ker (MonoidHom.mem_ker.mpr r.π_t)

theorem tau_z : r.tau r.z = r.z := by
  rw [r.tau_ker (MonoidHom.mem_ker.mpr r.π_z)]
  exact inv_eq_iff_mul_eq_one.mpr (by rw [← sq, r.z_sq])

def c : D := r.z ^ r.eps.val

theorem c_central (x : D) : r.c * x = x * r.c :=
  (Subgroup.mem_center_iff.mp ((Subgroup.center D).pow_mem r.z_central _) x).symm

theorem tau_c : r.tau r.c = r.c := by rw [c, map_pow, r.tau_z]

abbrev Carrier := DoubleCover.Model r.tau r.c r.tau_tau r.c_central r.tau_c

abbrev incl : D →* r.Carrier := DoubleCover.incl r.tau_tau r.c_central r.tau_c

abbrev y : r.Carrier := DoubleCover.gen r.tau_tau r.c_central r.tau_c

theorem card : Nat.card r.Carrier = Nat.card D * 2 :=
  DoubleCover.card_model r.tau_tau r.c_central r.tau_c

theorem inj : Function.Injective r.incl :=
  DoubleCover.incl_injective r.tau_tau r.c_central r.tau_c

theorem y_outside : r.y ∉ r.incl.range :=
  DoubleCover.gen_notMem_range r.tau_tau r.c_central r.tau_c

theorem y_square : r.y ^ 2 = r.incl r.c :=
  DoubleCover.gen_sq r.tau_tau r.c_central r.tau_c

theorem y_conj (x : D) : MulAut.conj r.y (r.incl x) = r.incl (r.tau x) :=
  DoubleCover.gen_conj r.tau_tau r.c_central r.tau_c x

theorem card_power : Nat.card r.Carrier = 2 ^ (d + h + 1) := by
  rw [r.card, r.marked.card, pow_succ]

theorem cases_word (a : r.Carrier) : ∃ u : D, a = r.incl u ∨ a = r.incl u * r.y := by
  obtain ⟨x, b⟩ := a
  refine ⟨x, ?_⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr (DoubleCover.incl_mul_gen r.tau_tau r.c_central r.tau_c x).symm

/-- Auf der zweiten Nebenklasse ist das Quadrat das affine Polynom. -/
theorem square_word (x : D) :
    (r.incl x * r.y) ^ 2 = r.incl (r.z ^ (r.value x + r.eps).val) := by
  rw [CyclicAction.square_shift, CyclicAction.delta, r.y_conj, r.y_square, ← map_mul, ← map_mul]
  change r.incl (x * r.action x * r.c) = _
  rw [action, mul_inv_cancel_left, r.z_pow_add]
  rfl

theorem series_eq : series r.Carrier 1 = Subgroup.zpowers (r.incl r.t) := by
  apply le_antisymm
  · rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨u, rfl | rfl⟩ := r.cases_word a
    · obtain ⟨i, hi⟩ := r.marked.squares u
      rw [← map_pow, hi, map_pow]
      exact Subgroup.npow_mem_zpowers _ _
    · rw [r.square_word, z, ← pow_mul, map_pow]
      exact Subgroup.npow_mem_zpowers _ _
  · rw [← MonoidHom.map_zpowers, ← r.marked.series_eq, Subgroup.map_le_iff_le_comap,
      series_one_eq (G := D)]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change r.incl (x ^ 2) ∈ series r.Carrier 1
    rw [map_pow]
    exact CyclicAction.square_mem _

theorem series_order : Nat.card (series r.Carrier 1) = 2 ^ h := by
  rw [r.series_eq, Nat.card_zpowers, orderOf_injective _ r.inj, r.marked.order]

theorem series_cyclic : IsCyclic (series r.Carrier 1) := by
  rw [r.series_eq]
  exact Subgroup.isCyclic_zpowers _

theorem incl_mem_H (x : D) : r.incl x ∈ CyclicAction.H r.Carrier := by
  rw [CyclicAction.mem_H_iff, r.series_eq]
  intro a ha
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hc : Commute (r.incl x) (r.incl r.t) := by
    change r.incl x * r.incl r.t = r.incl r.t * r.incl x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp r.marked.central x]
  exact hc.zpow_right _

theorem y_notMem_H : r.y ∉ CyclicAction.H r.Carrier := by
  intro hy
  have ht : r.incl r.t ∈ series r.Carrier 1 := by rw [r.series_eq]; exact Subgroup.mem_zpowers _
  have he := CyclicAction.mem_H_iff_fix.mp hy _ ht
  rw [r.y_conj, r.tau_t] at he
  have hs : r.t ^ 2 = 1 := by rw [sq]; exact inv_eq_iff_mul_eq_one.mp (r.inj he)
  have ho := orderOf_le_of_pow_eq_one (by decide : 0 < 2) hs
  rw [r.marked.order] at ho
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < h from r.hh)).not_ge ho

theorem noncentral : ¬series r.Carrier 1 ≤ Subgroup.center r.Carrier := by
  intro hcen
  apply r.y_notMem_H
  rw [CyclicAction.H_eq_top_iff.mpr hcen]
  exact Subgroup.mem_top _

theorem centralizer_eq : CyclicAction.H r.Carrier = r.incl.range := by
  apply le_antisymm
  · intro a ha
    obtain ⟨u, rfl | rfl⟩ := r.cases_word a
    · exact ⟨u, rfl⟩
    · exact (r.y_notMem_H (((CyclicAction.H _).mul_mem_cancel_left (r.incl_mem_H u)).mp ha)).elim
  · rintro _ ⟨u, rfl⟩
    exact r.incl_mem_H u

/-- Eine beliebige Gruppe mit den angegebenen Erweiterungsdaten wird
durch die Normalwörter des Modells eindeutig parametrisiert. -/
theorem universal {G : Type} [Group G] [Finite G] (i : D →* G) (a : G)
    (hcard : Nat.card G = Nat.card D * 2) (hi : Function.Injective i)
    (ha : a ∉ i.range) (hs : a ^ 2 = i (r.z ^ r.eps.val))
    (hconj : ∀ x : D, MulAut.conj a (i x) = i (x⁻¹ * r.z ^ (r.value x).val)) :
    ∃! e : r.Carrier ≃* G, (∀ x, e (r.incl x) = i x) ∧ e r.y = a :=
  DoubleCover.existsUnique_modelEquiv r.tau_tau r.c_central r.tau_c i a hcard hi ha hs hconj

theorem same_data {G J : Type} [Group G] [Group J] [Finite G] [Finite J]
    (i : D →* G) (a : G) (j : D →* J) (b : J)
    (hG : Nat.card G = Nat.card D * 2) (hJ : Nat.card J = Nat.card D * 2)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ha : a ∉ i.range) (hb : b ∉ j.range)
    (has : a ^ 2 = i (r.z ^ r.eps.val)) (hbs : b ^ 2 = j (r.z ^ r.eps.val))
    (hac : ∀ x : D, MulAut.conj a (i x) = i (x⁻¹ * r.z ^ (r.value x).val))
    (hbc : ∀ x : D, MulAut.conj b (j x) = j (x⁻¹ * r.z ^ (r.value x).val)) :
    ∃ e : G ≃* J, (∀ x, e (i x) = j x) ∧ e a = b :=
  DoubleCover.exists_equiv_of_same_data r.tau_tau r.c_central r.tau_c i a j b
    hG hJ hi hj ha hb has hbs hac hbc

end Data
end Gruppen2048.Binary.CyclicModel
