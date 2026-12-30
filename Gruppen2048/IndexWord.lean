module

public import Gruppen2048.IndexTwo
public import Gruppen2048.Feasible

/-!
Eine Gruppe der Ordnung 2.048 mit zyklischer Untergruppe vom Index zwei
hat eindeutige Normalwörter xⁱ und xⁱy. Gleiche Relationen liefern dadurch
einen Isomorphismus. Alle fünf gewählten Paare haben genau Klasse 10.
-/

@[expose] public section

namespace Gruppen2048
namespace IndexWord

abbrev Words := Fin 1024 × Bool
variable {G H : Type} [Group G] [Group H] {x y : G} {p : ℕ × ℕ}

def eval (x y : G) (w : Words) : G := if w.2 then x ^ w.1.val * y else x ^ w.1.val

theorem bijective [Finite G] (hc : Nat.card G = 2048) (hx : orderOf x = 1024)
    (hy : y ∉ Subgroup.zpowers x) : Function.Bijective (eval x y) := by
  let := Fintype.ofFinite G
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have hpow (i j : Fin 1024) (h : x ^ i.val = x ^ j.val) : i = j := by
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := x) _ _ h
    · exact hx.symm ▸ i.isLt
    · exact hx.symm ▸ j.isLt
  have disjoint (i j : Fin 1024) (h : x ^ i.val * y = x ^ j.val) : False := by
    apply hy
    rw [← eq_inv_mul_iff_mul_eq.mpr h |>.symm]
    exact (Subgroup.zpowers x).mul_mem
      ((Subgroup.zpowers x).inv_mem (Subgroup.npow_mem_zpowers _ _))
        (Subgroup.npow_mem_zpowers _ _)
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c <;> simp only [eval, Bool.false_eq_true, ite_false, ite_true] at h
    · rw [hpow i j h]
    · exact (disjoint j i h.symm).elim
    · exact (disjoint i j h).elim
    · rw [hpow i j (mul_right_cancel h)]
  · rw [← Nat.card_eq_fintype_card (α := G), hc, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]

def word (n : ℕ) (b : Bool) : Words := (⟨n % 1024, Nat.mod_lt _ (by decide)⟩, b)

def prod (p : ℕ × ℕ) (u v : Words) : Words :=
  word (u.1.val + (if u.2 then p.1 * v.1.val else v.1.val) +
    (if u.2 && v.2 then p.2 else 0)) (u.2 ^^ v.2)

theorem eval_word (hx : orderOf x = 1024) (y : G) (n : ℕ) (b : Bool) :
    eval x y (word n b) = if b then x ^ n * y else x ^ n := by
  simp only [eval, word, ← hx, pow_mod_orderOf]

theorem eval_prod (hx : orderOf x = 1024)
    (ha : y * x * y⁻¹ = x ^ p.1) (hb : y ^ 2 = x ^ p.2) (u v : Words) :
    eval x y (prod p u v) = eval x y u * eval x y v := by
  have hmove (j : ℕ) : y * x ^ j = x ^ (p.1 * j) * y := by
    have h : MulAut.conj y x = x ^ p.1 := ha
    have hc := map_pow (MulAut.conj y) x j
    rw [h, MulAut.conj_apply, ← pow_mul] at hc
    exact mul_inv_eq_iff_eq_mul.mp hc
  rcases u with ⟨i,b⟩
  rcases v with ⟨j,c⟩
  rw [prod, eval_word hx]
  cases b <;> cases c <;> simp only [eval, Bool.false_eq_true, ite_false, ite_true, Bool.false_and,
    Bool.true_and, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, add_zero, pow_add]
  · exact mul_assoc _ _ _
  · rw [mul_assoc _ y, hmove, mul_assoc]
  · rw [mul_assoc _ y, ← mul_assoc y, hmove, mul_assoc _ y y, ← sq, hb, mul_assoc]

end IndexWord

open IndexWord

theorem same_pair_iso {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {p : ℕ × ℕ} (hg : Nat.card G = 2048) (hh : Nat.card H = 2048)
    (h : HasPair G p) (h' : HasPair H p) : Nonempty (G ≃* H) := by
  obtain ⟨x, y, hx, hy, ha, hb⟩ := h
  obtain ⟨v, w, hv, hw, hc, hd⟩ := h'
  let e := Equiv.ofBijective _ (bijective hg hx hy)
  let f := Equiv.ofBijective _ (bijective hh hv hw)
  refine ⟨{ toEquiv := e.symm.trans f, map_mul' := ?_ }⟩
  intro u z
  obtain ⟨i, rfl⟩ := e.surjective u
  obtain ⟨j, rfl⟩ := e.surjective z
  have h₁ : e (prod p i j) = e i * e j := eval_prod hx ha hb i j
  rw [← h₁]
  change f (e.symm (e (prod p i j))) = f (e.symm (e i)) * f (e.symm (e j))
  rw [e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
  exact eval_prod hv hc hd i j

theorem pair_height {p : ℕ × ℕ} (a : Law 2048) (hp : p ∈ normalPairs)
    (h : HasPair (Carrier a) p) : height (isoType a) = 10 := by
  obtain ⟨x, y, hx, hy, ha, hb⟩ := h
  have heven : ∀ i : ℕ, 2 ∣ i + p.1 * i + p.2 := by
    intro i
    simp only [normalPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
  have hxpow : x ^ 1024 = 1 := by rw [← hx, pow_orderOf_eq_one]
  have he (z : Carrier a) : z ^ 1024 = 1 := by
    obtain ⟨⟨i, b⟩, rfl⟩ := (bijective (card_carrier a) hx hy).surjective z
    cases b
    · change (x ^ i.val) ^ 1024 = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, hxpow, one_pow]
    · have hsq := (eval_prod hx ha hb (i,true) (i,true)).symm
      rw [prod, eval_word hx] at hsq
      change eval x y (i,true) * eval x y (i,true) = x ^ (i.val + p.1 * i.val + p.2) at hsq
      change eval x y (i,true) ^ (2 * 512 : ℕ) = 1
      rw [pow_mul, sq, hsq]
      obtain ⟨n, hn⟩ := heven i.val
      rw [hn, ← pow_mul, Nat.mul_right_comm 2 n 512, pow_mul,
        show 2 * 512 = 1024 from rfl, hxpow, one_pow]
  have hne : height (isoType a) ≠ 11 := by
    intro hc
    have := (height_eleven_iff a).mp hc
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Carrier a)
    have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 1024) (he z)
    rw [orderOf_eq_card_of_forall_mem_zpowers hz, card_carrier] at hle
    omega
  have hmem := pow_mem_series x (height (isoType a))
  rw [(height_mk_le a _).mp le_rfl, Subgroup.mem_bot, ← orderOf_dvd_iff_pow_eq_one, hx] at hmem
  have hl : 10 ≤ height (isoType a) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.pow_pos (by decide)) hmem)
  have hu := height_le (isoType a)
  omega

/-- Ein Erzeuger der zyklischen ersten Untergruppe kann als Quadrat
gewählt werden. Sonst hätte jedes ihrer erzeugenden Quadrate Ordnung
höchstens 256 und damit auch jedes Produkt davon. -/
theorem order_1024_of_height (a : Law 2048) (h : height (isoType a) = 10) :
    ∃ x : Carrier a, orderOf x = 1024 := by
  have h1 := remaining_le (isoType a) 1 9 (by omega)
  have h2 := remaining_le (isoType a) 2 8 (by omega)
  have hs := weight_strict (isoType a) 1 (by omega)
  have hf := first_ge_two (isoType a) (by omega)
  rw [layer, weight_start] at hf
  change 2 ≤ 11 - weight (isoType a) 1 at hf
  change weight (isoType a) 2 < weight (isoType a) 1 at hs
  have hu : Nat.card (series (Carrier a) 1) = 512 := by
    rw [order_series, show weight (isoType a) 1 = 9 by omega]
    decide
  have hv : Nat.card (series (Carrier a) 2) = 256 := by
    rw [order_series, show weight (isoType a) 2 = 8 by omega]
    decide
  have hcyc := cyclic_of_second_one (order_law a) (by rw [hu, hv])
  by_contra! hno
  have hpow (x : Carrier a) : (x ^ 2) ^ 256 = 1 := by
    have hbig := pow_mem_series x 10
    rw [(height_mk_le a 10).mp h.le, Subgroup.mem_bot] at hbig
    obtain ⟨k, hk, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_iff_pow_eq_one.mpr hbig)
    have hlt : k < 10 := lt_of_le_of_ne hk (fun he => hno x (by rw [horder, he]; decide))
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, horder]
    exact pow_dvd_pow 2 (show k ≤ 9 by omega)
  have hall (x : series (Carrier a) 1) : x ^ 256 = 1 := by
    apply Subtype.ext
    change x.val ^ 256 = 1
    have hx := x.property
    generalize x.val = g at hx ⊢
    rw [series_one_eq] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => obtain ⟨z, rfl⟩ := hy; exact hpow z
    | one => exact one_pow _
    | inv y _ ih => rw [inv_pow, ih, inv_one]
    | mul y z hy hz ih jh =>
      rw [← series_one_eq] at hy hz
      have hc : Commute y z := by
        let := IsCyclic.commGroup (α := series (Carrier a) 1)
        exact congrArg Subtype.val (mul_comm (⟨y,hy⟩ : series (Carrier a) 1) ⟨z,hz⟩)
      rw [hc.mul_pow, ih, jh, one_mul]
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := series (Carrier a) 1)
  have hw' := orderOf_le_of_pow_eq_one (by decide : 0 < 256) (hall w)
  rw [orderOf_eq_card_of_forall_mem_zpowers hw, hu] at hw'
  omega

end Gruppen2048
