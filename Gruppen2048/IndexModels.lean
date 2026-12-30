module

public import Gruppen2048.IndexTwo

/-!
# Fünf Modelle mit zyklischer Untergruppe vom Index zwei

Auf ℤ/1024ℤ × Bool beschreiben der Konjugationsfaktor und das Quadrat
eines Nebenklassenvertreters die Multiplikation. Die Unterscheidung der
Gruppen gelingt über Kommutativität, zentrale Quadrate und das Verhalten
der Elemente mit beziehungsweise ohne triviales Quadrat.
-/

@[expose] public section

namespace Gruppen2048

namespace IndexModels

private abbrev P := {p // p ∈ normalPairs}
private abbrev R := ZMod 1024
private def a (p : P) : R := p.val.1
private def b (p : P) : R := p.val.2

private theorem valid (p : P) : a p * a p = 1 ∧ a p * b p = b p := by
  obtain ⟨p,hp⟩ := p
  unfold a b
  dsimp only
  simp only [normalPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private def op (p : P) (g h : R × Bool) : R × Bool :=
  (g.1 + (if g.2 then a p * h.1 else h.1) + (if g.2 && h.2 then b p else 0), g.2 ^^ h.2)

private def inv (p : P) (g : R × Bool) : R × Bool :=
  ((if g.2 then -(a p * g.1) - b p else -g.1), g.2)

private def Model (_p : P) := R × Bool

private instance (p : P) : Finite (Model p) := inferInstanceAs (Finite (R × Bool))

private instance (p : P) : Group (Model p) where
  mul := op p
  one := (0, false)
  inv := inv p
  mul_assoc := by
    rintro ⟨i,e⟩ ⟨j,f⟩ ⟨k,g⟩
    change op p (op p (i,e) (j,f)) (k,g) = op p (i,e) (op p (j,f) (k,g))
    cases e <;> cases f <;> cases g <;>
      simp [op, mul_add, ← mul_assoc, (valid p).1, (valid p).2, add_assoc] <;> ac_rfl
  one_mul := by
    rintro ⟨i,e⟩
    change op p (0,false) (i,e) = (i,e)
    simp [op]
  mul_one := by
    rintro ⟨i,e⟩
    change op p (i,e) (0,false) = (i,e)
    cases e <;> simp [op]
  inv_mul_cancel := by
    rintro ⟨i,e⟩
    change op p (inv p (i,e)) (i,e) = (0,false)
    cases e <;> simp [op, inv, sub_add_eq_add_sub]

private theorem model_card (p : P) : Nat.card (Model p) = 2048 := by
  rw [Model, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
    Fintype.card_bool]

private def r (p : P) (i : R) : Model p := (i, false)
private def t (p : P) (i : R) : Model p := (i, true)

private theorem rr (p : P) (i j : R) : r p i * r p j = r p (i + j) := by
  change op p (i,false) (j,false) = (i+j,false)
  simp [op]

private theorem rt (p : P) (i j : R) : r p i * t p j = t p (i + j) := by
  change op p (i,false) (j,true) = (i+j,true)
  simp [op]

private theorem tr (p : P) (i j : R) : t p i * r p j = t p (i + a p * j) := by
  change op p (i,true) (j,false) = (i+a p*j,true)
  simp [op]

private theorem tt (p : P) (i j : R) : t p i * t p j = r p (i + a p * j + b p) := rfl

private theorem r_inj (p : P) : Function.Injective (r p) :=
  fun _ _ h => congrArg (fun g : Model p => g.1) h

private theorem t_inj (p : P) : Function.Injective (t p) :=
  fun _ _ h => congrArg (fun g : Model p => g.1) h

private theorem r_pow (p : P) (n : ℕ) : r p 1 ^ n = r p n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ n ih => rw [pow_succ, ih, rr, Nat.cast_succ]

private theorem model_pair (p : P) : HasPair (Model p) p.val := by
  refine ⟨r p 1, t p 0, ?_, ?_, ?_, ?_⟩
  · apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, r_pow, ZMod.natCast_self]
      rfl
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      apply r_inj p
      rw [← r_pow, pow_orderOf_eq_one]
      rfl
  · rintro ⟨n, hn⟩
    dsimp only at hn
    cases n with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, r_pow] at hn
      exact Bool.false_ne_true (congrArg (fun g : Model p => g.2) hn)
    | negSucc n =>
      rw [zpow_negSucc, r_pow] at hn
      exact Bool.false_ne_true (congrArg (fun g : Model p => g.2) hn)
  · rw [mul_inv_eq_iff_eq_mul, r_pow, tr, rt, zero_add, mul_one, add_zero]
    rfl
  · rw [sq, tt, mul_zero, add_zero, zero_add, r_pow]
    rfl

private theorem options {p : P} (g : Model p) : (∃ i, g = r p i) ∨ ∃ i, g = t p i := by
  obtain ⟨i, e⟩ := g
  cases e
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

private theorem abelian {p : P} (ha : a p = 1) (g h : Model p) : g * h = h * g := by
  rcases options g with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases options h with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp [rr, rt, tr, tt, ha, add_comm]

private theorem central_rotation {p : P} {i : R} (hi : a p * i = i) (h : Model p) :
    r p i * h = h * r p i := by
  rcases options h with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [rr, rr, add_comm]
  · rw [rt, tr, hi, add_comm]

private theorem central_square {p : P} (ha : a p * 2 = 2) (g h : Model p) :
    g ^ 2 * h = h * g ^ 2 := by
  rcases options g with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [sq, rr, ← two_mul]
    apply central_rotation
    rw [← mul_assoc, ha]
  · rw [sq, tt]
    apply central_rotation
    rw [mul_add, mul_add, ← mul_assoc, (valid p).1, (valid p).2, one_mul, add_comm (a p * i)]

/-- Bei Konjugation durch Inversion haben alle Elemente außerhalb der
zyklischen Untergruppe dasselbe Quadrat. -/
private theorem commute_except {p : P} (ha : a p = -1) {g h : Model p}
    (hg : g ^ 2 ≠ r p (b p)) (hh : h ^ 2 ≠ r p (b p)) : g * h = h * g := by
  have within (u : Model p) (hu : u ^ 2 ≠ r p (b p)) : ∃ i, u = r p i := by
    rcases options u with hi | ⟨i,rfl⟩
    · exact hi
    · exact (hu (by rw [sq, tt, ha, neg_one_mul, add_neg_cancel, zero_add])).elim
  obtain ⟨i,rfl⟩ := within g hg
  obtain ⟨j,rfl⟩ := within h hh
  rw [rr, rr, add_comm]

private def Tests (A B C D : R) : Prop :=
  (A = 1 → C = 1) ∧
  (A * 2 = 2 → C * 2 = 2) ∧
  (A = -1 → B = 0 → 1 + C + D ≠ 0 → C = 1) ∧
  (A = -1 → B ≠ 0 → D = 0 → 2 + C * 2 = 0 → C * 2 = 2)

private instance (A B C D : R) : Decidable (Tests A B C D) := by
  unfold Tests
  infer_instance

private theorem tests {p q : P} (e : Model p ≃* Model q) : Tests (a p) (b p) (a q) (b q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha
    have hc : t q 0 * r q 1 = r q 1 * t q 0 := by
      apply e.symm.injective
      rw [map_mul, map_mul, abelian ha]
    rw [tr, rt, zero_add, mul_one, add_zero] at hc
    exact t_inj q hc
  · intro ha
    have hc : t q 0 * r q 1 ^ 2 = r q 1 ^ 2 * t q 0 := by
      apply e.symm.injective
      rw [map_mul, map_mul, map_pow, central_square ha]
    rw [sq, rr, tr, rt, zero_add, add_zero, one_add_one_eq_two] at hc
    exact t_inj q hc
  · intro ha hb hn
    have he (g : Model q) (hg : g ^ 2 ≠ 1) : e.symm g ^ 2 ≠ r p (b p) := by
      rw [hb, ← map_pow]
      exact mt e.symm.map_eq_one_iff.mp hg
    have hc : t q 1 * r q 1 = r q 1 * t q 1 := by
      apply e.symm.injective
      rw [map_mul, map_mul]
      apply commute_except ha (he _ ?_) (he _ ?_)
      · rw [sq, tt, mul_one]
        exact fun h => hn (r_inj q h)
      · rw [sq, rr]
        exact fun h => (by decide : (1 : R) + 1 ≠ 0) (r_inj q h)
    rw [tr, rt, mul_one] at hc
    exact add_left_cancel (t_inj q hc)
  · intro ha hb hd hn
    have he (g : Model q) (hg : g ^ 2 = 1) : e.symm g ^ 2 ≠ r p (b p) := by
      rw [← map_pow, hg, map_one]
      exact fun h => hb (r_inj p h.symm)
    have hc : t q 0 * t q 2 = t q 2 * t q 0 := by
      apply e.symm.injective
      rw [map_mul, map_mul]
      apply commute_except ha (he _ ?_) (he _ ?_)
      · rw [sq, tt, hd, mul_zero, add_zero, add_zero]
        rfl
      · rw [sq, tt, hd, hn, add_zero]
        rfl
    rw [tt, tt, mul_zero, zero_add, hd, add_zero, add_zero, add_zero] at hc
    exact r_inj q hc

private theorem distinct {p q : P} (e : Model p ≃* Model q) : p = q := by
  apply Subtype.ext
  have hp := tests e
  have hq := tests e.symm
  revert hp hq
  unfold a b
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  dsimp only
  simp only [normalPairs, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem pair_transfer {G H : Type} [Group G] [Group H] {p : ℕ × ℕ}
    (e : G ≃* H) (h : HasPair G p) : HasPair H p := by
  obtain ⟨x, y, hx, hy, hx', hy'⟩ := h
  refine ⟨e x, e y, (e.orderOf_eq _).trans hx, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hm
    apply hy
    refine Subgroup.mem_zpowers_iff.mpr ⟨n,e.injective ?_⟩
    rwa [map_zpow]
  · rw [← map_inv, ← map_mul, ← map_mul, hx', map_pow]
  · rw [← map_pow, hy', map_pow]

end IndexModels

open IndexModels in
/-- Alle fünf Parameterpaare werden von paarweise nichtisomorphen
Gruppen der Ordnung 2048 realisiert. -/
theorem index_models : ∃ f : {p // p ∈ normalPairs} → Law 2048,
    (∀ p, HasPair (Carrier (f p)) p.val) ∧ Function.Injective (fun p => isoType (f p)) := by
  have exists_model (p : P) := represented (Model p) (model_card p)
  choose f hf using exists_model
  refine ⟨f, ?_, ?_⟩
  · intro p
    obtain ⟨e⟩ := hf p
    exact pair_transfer e.symm (model_pair p)
  · intro p q hpq
    obtain ⟨e⟩ := (isoType_eq_iff (f p) (f q)).mp hpq
    obtain ⟨u⟩ := hf p
    obtain ⟨v⟩ := hf q
    exact distinct (u.symm.trans (e.trans v))

end Gruppen2048
