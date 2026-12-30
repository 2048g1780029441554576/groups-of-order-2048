module

public import Gruppen2048.ThirdSingleDeep

/-!
# Auf eine eindimensionale dritte Schicht folgen nur Einsen

Für jedes i ≥ 2 gilt modulo Pᵢ₊₃, dass Pᵢ₊₂ in der von den Quadraten
von Pᵢ erzeugten Untergruppe liegt. Der Induktionsanfang ist die Aussage
über elementarabelsches P₂. Für den Schritt nutzt man die Hall-Witt-Identität,
um [Pᵢ₊₁,P₂] modulo Pᵢ₊₄ zu beseitigen. Die Quadratabbildung auf Pᵢ
kontrolliert nun entweder die nächste oder die übernächste Schicht.
-/

@[expose] public section

namespace Gruppen2048.ThirdSingle

open scoped commutatorElement
open LastPair

variable {G : Type} [Group G] {i : ℕ}

theorem comm_first (u : series G i) (w : G) (hw : w ∈ series G 1) :
    ⁅u.val,w⁆ ∈ series G (i+2) := by
  let N := series G (i+2)
  let q := QuotientGroup.mk' N
  have hend := (series_quotient_eq_bot_iff N (i+2)).mpr le_rfl
  have hu : q u.val ∈ series (G ⧸ N) i :=
    (mem_map_iff (series_antitone (Nat.le_add_right i 2)) _).mpr u.property
  have hv : q w ∈ series (G ⧸ N) 1 :=
    (mem_map_iff (series_antitone (by omega : 1 ≤ i+2)) _).mpr hw
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅u.val,w⁆ = 1
  rw [map_commutatorElement]
  exact first_le_ker hend ⟨_,hu⟩ hv

/-- Hall-Witt für Pᵢ, P₁ und G. Von den drei iterierten Kommutatoren
verschwinden zwei unmittelbar, der dritte liefert die Behauptung. -/
theorem comm_second (hend : series G (i+3) = ⊥) (u : series G i) (v : G)
    (hv : v ∈ series G 2) : Commute v u.val := by
  obtain ⟨hs,hc⟩ := (series_succ_eq_bot_iff (i+2)).mp hend
  have hle : series G 2 ≤ Subgroup.centralizer ({u.val} : Set G) := by
    apply (generated (i := 1) _).mpr
    constructor
    · intro w
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply Commute.symm
      have hh := comm_first u w.val w.property
      have hw : Commute w.val ⁅u.val,w.val⁆ := Subgroup.mem_center_iff.mp (hc hh) w.val
      exact commutatorElement_eq_one_iff_commute.mp
        ((hw.commutatorElement_pow_right 2).symm.trans (hs _ hh))
    · intro w x
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply commutatorElement_eq_one_iff_commute.mp
      have h := conj_commutatorElement_left_commutatorElement_mul w.val⁻¹ x u.val
      have h1 : ⁅⁅u.val⁻¹,w.val⁻¹⁆,x⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp
          (hc (comm_first (u⁻¹) _ ((series G 1).inv_mem w.property))) x).symm
      have h2 : ⁅⁅x⁻¹,u.val⁆,w.val⁻¹⁆ = 1 := by
        have hx : ⁅x⁻¹,u.val⁆ ∈ series G (i+1) := by
          rw [← commutatorElement_inv]
          exact (series G (i+1)).inv_mem (bracket_mem u x⁻¹)
        exact first_le_ker (i := i+1) hend ⟨_,hx⟩ ((series G 1).inv_mem w.property)
      rw [h1,h2] at h
      simpa [mul_assoc, inv_mul_eq_one, mul_eq_right] using h
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle hv)

abbrev squares (G : Type) [Group G] (i : ℕ) :=
  (series (series G i) 1).map (series G i).subtype

theorem mem_squares (u : series G i) : u.val ^ 2 ∈ squares G i :=
  ⟨u ^ 2,pow_mem_series u 1,rfl⟩

theorem squares_le {N : Subgroup G} (h : ∀ u : series G i, u.val ^ 2 ∈ N) :
    squares G i ≤ N := by
  unfold squares
  rw [series_one_eq, MonoidHom.map_closure]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  exact h u

theorem squares_sub (G : Type) [Group G] (i : ℕ) :
    squares G i ≤ series G (i+1) := squares_le square_mem

variable [Finite G]

private theorem elementary_step (i : ℕ) (hi : 2 ≤ i)
    (hend : series G (i+3) = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hs : ∀ u : series G i, (u : G) ^ 2 = 1) : series G (i+2) = ⊥ := by
  induction i, hi using Nat.le_induction generalizing G with
  | base => exact elementary_fourth hend he hs
  | succ i hi ih =>
    let N := squares G i ⊔ series G (i+3)
    have hN : N ≤ series G 3 :=
      sup_le ((squares_sub G i).trans (series_antitone (by omega))) (series_antitone (by omega))
    have hend' : series (G ⧸ N) (i+3) = ⊥ :=
      (series_quotient_eq_bot_iff N _).mpr le_sup_right
    have hex := quotient_exp (i := i) (N := N) (fun u => Subgroup.mem_sup_left (mem_squares u))
    have hle : series G (i+2) ≤ N :=
      (series_quotient_eq_bot_iff N _).mp (ih hend' (quotient_index (i := 2) he hN) hex)
    have hc : squares G i ≤ Subgroup.center G := by
      apply squares_le
      intro u
      apply Subgroup.mem_center_iff.mpr
      intro z
      symm
      apply commutatorElement_eq_one_iff_mul_comm.mp
      have hh : Commute u.val ⁅u.val,z⁆ := comm_second (i := i+1) hend
        ⟨_,bracket_mem u z⟩ _ (series_antitone hi u.property)
      exact (hh.commutatorElement_pow_left 2).symm.trans (hs ⟨_,bracket_mem u z⟩)
    exact (series_succ_eq_bot_iff (i+2)).mpr
      ⟨fun x hx => hs ⟨x, series_antitone (Nat.le_succ (i+1)) hx⟩,
        hle.trans (sup_le hc ((series_succ_eq_bot_iff (i+3)).mp hend).2)⟩

theorem two_step (hi : 2 ≤ i) (hend : series G (i+3) = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2) :
    series G (i+2) ≤ squares G i := by
  let N := squares G i
  have hN : N ≤ series G 3 := (squares_sub G i).trans (series_antitone (by omega))
  have hend' : series (G ⧸ N) (i+3) = ⊥ :=
    (series_quotient_eq_bot_iff N _).mpr (hend.le.trans bot_le)
  exact (series_quotient_eq_bot_iff N _).mp (elementary_step i hi hend'
    (quotient_index (i := 2) he hN) (quotient_exp (N := N) mem_squares))


omit [Finite G] in
/-- Wenn alle Quadrate schon im letzten Glied liegen, verschwinden
die Quadrate des vorletzten Gliedes. -/
private theorem next_exp (hi : 2 ≤ i) (hend : series G (i+3) = ⊥)
    (hs : ∀ u : series G i, (u : G) ^ 2 ∈ series G (i+2)) :
    ∀ v : series G (i+1), (v : G) ^ 2 = 1 := by
  let f := squareHom (i := i+1) hend (by omega)
  let N := f.ker.map (series G (i+1)).subtype
  obtain ⟨hl,hc⟩ := (series_succ_eq_bot_iff (i+2)).mp hend
  have hn : series G (i+1) ≤ N := by
    apply (generated (i := i) N).mpr
    constructor
    · intro u
      exact ⟨⟨_,square_mem u⟩,hl _ (hs u),rfl⟩
    · intro u x
      have hh : ⁅u.val,x⁆ ^ 2 = 1 := by
        rw [← bracket_square hend (by omega : 1 ≤ i) u]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp
          (hc (hs u)) x).symm
      exact ⟨⟨_,bracket_mem u x⟩,hh,rfl⟩
  intro v
  obtain ⟨w,hw,he⟩ := hn v.property
  have hv : w = v := Subtype.ext he
  subst w
  exact hw

/-- Zwei bekannte Schichtgrößen eins genügen für die Fortsetzung der
Induktion. Entscheidend ist, ob ein Quadrat die unmittelbar folgende
Schicht erreicht oder erst die übernächste. -/
theorem next_bound (hi : 2 ≤ i) (hend : series G (i+3) = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (h0 : Nat.card (series G i) = Nat.card (series G (i+1)) * 2)
    (h1 : Nat.card (series G (i+1)) = Nat.card (series G (i+2)) * 2) :
    Nat.card (series G (i+2)) ≤ 2 := by
  by_cases hs : ∀ u : series G i, (u : G) ^ 2 ∈ series G (i+2)
  · let f : series G i →* G := {
      toFun := fun u => u.val ^ 2
      map_one' := one_pow _
      map_mul' := fun u v => (comm_second hend v _ (series_antitone hi u.property)).mul_pow 2
    }
    have hf : Nat.card f.range ≤ 2 :=
      image_bound (series_antitone (Nat.le_succ i)) h0 f
        (fun u hu => next_exp hi hend hs ⟨u.val,hu⟩)
    have hle : squares G i ≤ f.range := squares_le (fun u => ⟨u,rfl⟩)
    exact (Subgroup.card_le_of_le ((two_step hi hend he).trans hle)).trans hf
  · push Not at hs
    obtain ⟨u,hu⟩ := hs
    exact bound_of_square hend (by omega) h1 u hu

end Gruppen2048.ThirdSingle

namespace Gruppen2048

private theorem single_after_two (t : T) (h : layer t 2 = 1)
    (i : ℕ) (hi : 2 ≤ i) (h0 : layer t i ≤ 1) (h1 : layer t (i+1) ≤ 1) :
    layer t (i+2) ≤ 1 := by
  by_cases hl : i+2 < height t
  · have hi0 : layer t i = 1 := by
      have := weight_strict t i (by omega)
      unfold layer at *
      omega
    have hi1 : layer t (i+1) = 1 := by
      have := weight_strict t (i+1) (by omega)
      unfold layer at *
      omega
    obtain ⟨a,rfl⟩ := Quotient.exists_rep t
    change layer (isoType a) 2 = 1 at h
    change layer (isoType a) i = 1 at hi0
    change layer (isoType a) (i+1) = 1 at hi1
    let R := Carrier a ⧸ series (Carrier a) (i+3)
    have hend : series R (i+3) = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
    have he := LastPair.quotient_layer a (j := 2) (n := i+3) (by omega)
    have hu := LastPair.quotient_layer a (j := i) (n := i+3) (by omega)
    have hv := LastPair.quotient_layer a (j := i+1) (n := i+3) (by omega)
    have hw := LastPair.quotient_layer a (j := i+2) (n := i+3) le_rfl
    rw [h, pow_one] at he
    rw [hi0, pow_one] at hu
    rw [hi1, pow_one] at hv
    rw [hend, Subgroup.card_bot, one_mul] at hw
    have hb : Nat.card (series R (i+2)) ≤ 2 ^ 1 :=
      ThirdSingle.next_bound hi hend he hu hv
    rw [hw] at hb
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  · rw [layer, (height_le_iff t _).mp (Nat.le_of_not_gt hl), Nat.zero_sub]
    decide

/-- Ist die dritte Schicht eindimensional, so sind alle weiteren
Schichten eindimensional oder trivial. -/
theorem third_single_tail (t : T) (h : layer t 2 = 1) (i : ℕ) (hi : 2 ≤ i) :
    layer t i ≤ 1 := by
  suffices layer t i ≤ 1 ∧ layer t (i+1) ≤ 1 from this.1
  induction i, hi using Nat.le_induction with
  | base => exact ⟨h.le, third_single t h⟩
  | succ i hi ih => exact ⟨ih.2, single_after_two t h i hi ih.1 ih.2⟩

end Gruppen2048
