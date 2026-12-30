module

public import Gruppen2048.Parent
public import Gruppen2048.Profile

/-!
# Dimensionsschranke für aufeinanderfolgende Schichten

Modulo Pᵢ₊₂ sind Pᵢ₊₁ zentral und alle seine Elemente vom Quadrat eins.
Für i ≥ 1 bilden die Quadrate von Pᵢ das Bild eines Homomorphismus.
Jeder weitere Erzeuger von G modulo P₁ trägt höchstens ein weiteres
Kommutatorbild derselben maximalen Größe bei.
-/

@[expose] public section

namespace Gruppen2048

namespace LastPair

open scoped commutatorElement

variable {G : Type} [Group G] {i : ℕ}

section Counting

variable [Finite G]

/-- Liegt B im Kern einer Abbildung von A, so zählt das Bild höchstens
so viele Elemente wie der Index von B in A. -/
theorem image_bound {A B : Subgroup G} (hBA : B ≤ A) {r : ℕ}
    (h : Nat.card A = Nat.card B * r) (f : A →* G)
    (hf : ∀ u : A, (u : G) ∈ B → f u = 1) : Nat.card f.range ≤ r := by
  have hsub : B.subgroupOf A ≤ f.ker := fun u hu => hf u hu
  have hle := Subgroup.card_le_of_le hsub
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBA).toEquiv] at hle
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := B))
  exact (Nat.mul_le_mul_right _ hle).trans_eq ((Subgroup.card_ker_mul_card_range f).trans h)

/-- Das Produkt mit einer normalen Untergruppe ist bereits eine Untergruppe. -/
theorem join_bound (A B : Subgroup G) [B.Normal] :
    Nat.card ↥(A ⊔ B) ≤ Nat.card A * Nat.card B := by
  let f : A × B → ↥(A ⊔ B) := fun p =>
    ⟨p.1.val * p.2.val, Subgroup.mem_sup_of_normal_right.mpr
      ⟨_, p.1.property, _, p.2.property, rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  intro u
  obtain ⟨x,hx,y,hy,he⟩ := Subgroup.mem_sup_of_normal_right.mp u.property
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩), Subtype.ext he⟩

/-- Jeder echte Erweiterungsschritt verdoppelt die Ordnung mindestens. -/
theorem add_generator (J : Subgroup G) (d : ℕ)
    (hd : Nat.card G ≤ Nat.card J * 2 ^ (d+1)) :
    ∃ x : G, Nat.card G ≤ Nat.card ↥(J ⊔ Subgroup.zpowers x) * 2 ^ d := by
  by_cases hj : J = ⊤
  · refine ⟨1, ?_⟩
    rw [hj, top_sup_eq, Subgroup.card_top]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hj)
  refine ⟨x, ?_⟩
  have hlt : J < J ⊔ Subgroup.zpowers x := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro hle
    exact hx (hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
  have hc := Subgroup.card_lt_of_lt hlt
  obtain ⟨k,hk⟩ := Subgroup.card_dvd_of_le hlt.le
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    have hu := Nat.mul_le_mul_left (Nat.card J) (show k ≤ 1 by omega)
    rw [← hk, mul_one] at hu
    omega
  rw [pow_succ', ← Nat.mul_assoc] at hd
  rw [hk]
  exact hd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk2))

end Counting

theorem bracket_mem (u : series G i) (x : G) : ⁅(u : G), x⁆ ∈ series G (i+1) :=
  Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator u.property (Subgroup.mem_top x))

private theorem bracket_central (hend : series G (i+2) = ⊥)
    (u : series G i) (x : G) : ⁅(u : G), x⁆ ∈ Subgroup.center G :=
  ((series_succ_eq_bot_iff (i+1)).mp hend).2 (bracket_mem u x)

/-- In der zweiten Variablen ist der Kommutator multiplikativ,
weil das letzte Glied zentral ist. -/
def bracketRight (hend : series G (i+2) = ⊥) (u : series G i) : G →* G where
  toFun x := ⁅(u : G), x⁆
  map_one' := commutatorElement_one_right _
  map_mul' x y := by
    have hc := Subgroup.mem_center_iff.mp (bracket_central hend u y) x
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ x, hc,
      ← mul_assoc, mul_inv_cancel_right]

/-- In der ersten Variablen ist der Kommutator ebenfalls ein Homomorphismus. -/
def bracketLeft (hend : series G (i+2) = ⊥) (x : G) : series G i →* G where
  toFun u := ⁅(u : G), x⁆
  map_one' := commutatorElement_one_left _
  map_mul' u v := by
    have hc := Subgroup.mem_center_iff.mp (bracket_central hend v x) (u : G)
    have hc' := Subgroup.mem_center_iff.mp (bracket_central hend u x) ⁅(v : G), x⁆
    rw [Subgroup.coe_mul, commutatorElement_mul_left_eq_conj_mul, hc, mul_inv_cancel_right, hc']

/-- Die zweite Variable kann modulo P₁ genommen werden. -/
theorem first_le_ker (hend : series G (i+2) = ⊥) (u : series G i) :
    series G 1 ≤ (bracketRight hend u).ker := by
  rw [series_one_eq]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x, rfl⟩
  change bracketRight hend u (x ^ 2) = 1
  rw [map_pow]
  exact ((series_succ_eq_bot_iff (i+1)).mp hend).1 _ (bracket_mem u x)

/-- Für i ≥ 1 kommutieren die Elemente von Pᵢ paarweise. -/
theorem commute (hend : series G (i+2) = ⊥) (hi : 1 ≤ i) (u v : series G i) :
    Commute (u : G) (v : G) :=
  commutatorElement_eq_one_iff_commute.mp
    (first_le_ker hend u (series_antitone hi v.property))

/-- Die Quadratabbildung auf dem vorletzten Glied. -/
def squareHom (hend : series G (i+2) = ⊥) (hi : 1 ≤ i) : series G i →* G where
  toFun u := (u : G) ^ 2
  map_one' := one_pow _
  map_mul' u v := (commute hend hi u v).mul_pow 2

theorem square_trivial (hend : series G (i+2) = ⊥) (hi : 1 ≤ i)
    (u : series G i) (hu : (u : G) ∈ series G (i+1)) :
    squareHom hend hi u = 1 :=
  ((series_succ_eq_bot_iff (i+1)).mp hend).1 u hu

theorem bracket_trivial (hend : series G (i+2) = ⊥) (x : G)
    (u : series G i) (hu : (u : G) ∈ series G (i+1)) :
    bracketLeft hend x u = 1 := by
  have hc := ((series_succ_eq_bot_iff (i+1)).mp hend).2 hu
  exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc x).symm

/-- Eine Untergruppe enthält das letzte Glied genau dann, wenn sie alle
zugehörigen Quadrate und Kommutatoren enthält. -/
theorem generated (N : Subgroup G) : series G (i+1) ≤ N ↔
    (∀ u : series G i, (u : G) ^ 2 ∈ N) ∧ (∀ (u : series G i) (x : G), ⁅(u : G),x⁆ ∈ N) := by
  constructor
  · intro hn
    exact ⟨fun u => hn (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨_,u.property,rfl⟩)),
      fun u x => hn (bracket_mem u x)⟩
  · rintro ⟨hs,hb⟩
    rw [series_succ]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr ?_)
    · rintro _ ⟨x,hx,rfl⟩
      exact hs ⟨x,hx⟩
    · exact fun u hu x _ => hb ⟨u,hu⟩ x

variable [Finite G]

/-- Ausgehend von J werden die noch fehlenden Erzeuger hinzugefügt.
Mit jedem wächst der erfasste Teil des letzten Glieds um höchstens den
Faktor r, den Index des letzten im vorletzten Glied. -/
private theorem grow (hend : series G (i+2) = ⊥) {r : ℕ}
    (hr : Nat.card (series G i) = Nat.card (series G (i+1)) * r)
    (d : ℕ) (J N : Subgroup G) (hd : Nat.card G ≤ Nat.card J * 2 ^ d)
    (hs : ∀ u : series G i, (u : G) ^ 2 ∈ N)
    (hb : ∀ u : series G i, ∀ x ∈ J, ⁅(u : G),x⁆ ∈ N) :
    Nat.card (series G (i+1)) ≤ Nat.card N * r ^ d := by
  induction d generalizing J N with
  | zero =>
    rw [pow_zero,mul_one] at hd ⊢
    rw [J.eq_top_of_le_card hd] at hb
    exact Subgroup.card_le_of_le ((generated N).2 ⟨hs, fun u x => hb u x (Subgroup.mem_top x)⟩)
  | succ d ih =>
    obtain ⟨x,hx⟩ := add_generator J d hd
    let B := (bracketLeft hend x).range
    have hc : B ≤ Subgroup.center G := by
      rintro _ ⟨u,rfl⟩
      exact bracket_central hend u x
    let : B.Normal := Subgroup.normal_of_le_center hc
    have hB : Nat.card B ≤ r :=
      image_bound (series_antitone (Nat.le_succ i)) hr _ (bracket_trivial hend x)
    have hnew (u : series G i) : J ⊔ Subgroup.zpowers x ≤
        (N ⊔ B).comap (bracketRight hend u) := by
      apply sup_le
      · exact fun y hy => Subgroup.mem_sup_left (hb u y hy)
      · exact Subgroup.zpowers_le.mpr (Subgroup.mem_sup_right (show ⁅(u : G),x⁆ ∈ B from ⟨u,rfl⟩))
    have step := ih (J ⊔ Subgroup.zpowers x) (N ⊔ B) hx
      (fun u => Subgroup.mem_sup_left (hs u)) (fun u _ hy => hnew u hy)
    refine step.trans ?_
    rw [pow_succ', ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((join_bound N B).trans (Nat.mul_le_mul_left _ hB))

theorem last_card_bound {d e : ℕ} (hend : series G (i+2) = ⊥) (hi : 1 ≤ i)
    (hd : Nat.card G = Nat.card (series G 1) * 2 ^ d)
    (he : Nat.card (series G i) = Nat.card (series G (i+1)) * 2 ^ e) :
    Nat.card (series G (i+1)) ≤ 2 ^ ((d+1) * e) := by
  let S := (squareHom hend hi).range
  have hS : Nat.card S ≤ 2 ^ e :=
    image_bound (series_antitone (Nat.le_succ i)) he _ (square_trivial hend hi)
  have hs (u : series G i) : (u : G)^2 ∈ S := ⟨u,rfl⟩
  have hb (u : series G i) (x : G) (hx : x ∈ series G 1) : ⁅(u : G),x⁆ ∈ S := by
    have h : ⁅(u : G),x⁆ = 1 := first_le_ker hend u hx
    rw [h]
    exact S.one_mem
  refine (grow hend he d (series G 1) S hd.le hs hb).trans ?_
  rw [Nat.mul_comm (d+1), pow_mul, pow_succ']
  exact Nat.mul_le_mul_right _ hS

/-- Die bereits durchlaufenen Schichtgrößen bleiben beim Abbruch der
Reihe durch den Quotienten nach Pₙ erhalten. -/
theorem quotient_layer (a : Law 2048) {j n : ℕ} (hj : j+1 ≤ n) :
    Nat.card (series (Carrier a ⧸ series (Carrier a) n) j) =
    Nat.card (series (Carrier a ⧸ series (Carrier a) n) (j+1)) * 2 ^ layer (isoType a) j := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := series (Carrier a) n))
  rw [series_quotient_card_mul (series_antitone (Nat.le_of_succ_le hj)),
    Nat.mul_right_comm, series_quotient_card_mul (series_antitone hj)]
  exact (layer_order a j).symm

end LastPair

open LastPair in
/-- Jede Schicht nach der zweiten hat höchstens die Dimension der
vorherigen Schicht mal der um eins erhöhten Erzeugerzahl. -/
theorem next_layer_bound (t : T) (i : ℕ) (hi : 1 ≤ i) :
    layer t (i+1) ≤ (layer t 0 + 1) * layer t i := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  let R := Carrier a ⧸ series (Carrier a) (i+2)
  have hend : series R (i+2) = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have hd := quotient_layer a (j := 0) (n := i+2) (by omega)
  rw [series_zero, Subgroup.card_top] at hd
  have he := quotient_layer a (j := i) (n := i+2) (by omega)
  have hl := quotient_layer a (j := i+1) (n := i+2) le_rfl
  rw [hend, Subgroup.card_bot, one_mul] at hl
  have hb := last_card_bound hend hi hd he
  rw [hl] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
