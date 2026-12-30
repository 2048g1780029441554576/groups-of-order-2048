module

public import Gruppen2048.Coordinates
public import Gruppen2048.Quadratic
public import Gruppen2048.SquareIso

/-!
Exakte Klassifikation für jede zweiteilige Schichtfolge [d,k]. Die
Verknüpfungen auf dem Trägertyp werden vollständig durch die quadratischen
Abbildungen bis auf Quelle- und Zielbasiswechsel erfasst.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {G H : Type} [Group G] [Group H] {d k : ℕ}

theorem conjugate_squares (C : Coordinates G d k) (D : Coordinates H d k)
    (he : series G 2 = ⊥) (hf : series H 2 = ⊥)
    (a : BasisChange k) (b : BasisChange d)
    (h : ∀ x, a (C.q x) = D.q (b x)) : Nonempty (G ≃* H) := by
  obtain ⟨_, hc, _, hk⟩ := series_last_elementary (i := 1) he
  obtain ⟨_, hd, _, hl⟩ := series_last_elementary (i := 1) hf
  let A := AddEquiv.toMultiplicative a.toAddEquiv
  let B := AddEquiv.toMultiplicative b.toAddEquiv
  apply square_iso hc hd hk hl ((C.target.trans A).trans D.target.symm)
    ((C.source.trans B).trans D.source.symm) sq_mem sq_mem
  intro x y heq
  have hb : b (C.proj x) = D.proj y := by
    have e := congrArg D.source heq
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply] at e
    exact congrArg Multiplicative.toAdd e
  apply D.target.injective
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  have hx := h (C.proj x)
  rw [hb, C.q_proj he, D.q_proj hf] at hx
  exact hx

/-- Jede Gruppe der Klasse 2 besitzt eine Darstellung in der konstruierten Familie. -/
theorem twist_complete (l : Law 2048) (hp : profile (isoType l) = [d,k]) :
    ∃ s : Family d k, Nonempty (Carrier l ≃* Twist s) := by
  obtain ⟨he, hdk, _, hk⟩ := profile_info l hp
  obtain ⟨C⟩ := coordinates_exist he (d := d) (k := k)
    (by rw [hdk, order_law]) hk
  obtain ⟨s, hs⟩ := quad_complete C.q (C.q_zero he) (C.q_polar he) (C.q_span he)
  obtain ⟨D, hD⟩ := twist_coordinates s
  refine ⟨s, conjugate_squares C D he (twist_second s) (LinearEquiv.refl _ _)
    (LinearEquiv.refl _ _) ?_⟩
  intro x
  exact congrFun (hs.symm.trans hD.symm) x

theorem twist_iso_iff (s t : Family d k) :
    Nonempty (Twist s ≃* Twist t) ↔
      ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (quad s x) = quad t (b x) := by
  constructor
  · rintro ⟨e⟩
    exact twist_iso (quad_span s) (quad_span t) e
  · rintro ⟨a, b, h⟩
    obtain ⟨C, hC⟩ := twist_coordinates s
    obtain ⟨D, hD⟩ := twist_coordinates t
    apply conjugate_squares C D (twist_second s) (twist_second t) a b
    rw [hC, hD]
    exact h

def formRel (d k : ℕ) : Setoid (Family d k) where
  r s t := ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (quad s x) = quad t (b x)
  iseqv := {
    refl := fun s => (twist_iso_iff s s).mp ⟨MulEquiv.refl _⟩
    symm := by
      intro s t h
      obtain ⟨e⟩ := (twist_iso_iff s t).mpr h
      exact (twist_iso_iff t s).mp ⟨e.symm⟩
    trans := by
      intro s t u h j
      obtain ⟨e⟩ := (twist_iso_iff s t).mpr h
      obtain ⟨f⟩ := (twist_iso_iff t u).mpr j
      exact (twist_iso_iff s u).mp ⟨e.trans f⟩
  }

abbrev FormTypes (d k : ℕ) := Quotient (formRel d k)
def formClass (s : Family d k) : FormTypes d k := Quotient.mk _ s

theorem formClass_eq (s t : Family d k) :
    formClass s = formClass t ↔
      ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (quad s x) = quad t (b x) :=
  Quotient.eq

theorem class_two_formula (h : d + k = 11) (hk : 0 < k) :
    profileCount [d,k] = Nat.card (FormTypes d k) := by
  have existsLaw (s : Family d k) : ∃ a : Law 2048, Nonempty (Carrier a ≃* Twist s) := by
    apply represented
    rw [twist_card, h]
    decide
  choose law iso using existsLaw
  have eq (s t : Family d k) : isoType (law s) = isoType (law t) ↔ formRel d k s t := by
    change _ ↔ ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (quad s x) = quad t (b x)
    rw [isoType_eq_iff, ← twist_iso_iff]
    exact ⟨fun ⟨e⟩ => ⟨((iso s).some.symm.trans e).trans (iso t).some⟩,
      fun ⟨e⟩ => ⟨((iso s).some.trans e).trans (iso t).some.symm⟩⟩
  let f : FormTypes d k → {t : T // profile t = [d,k]} :=
    Quotient.lift (fun s => ⟨isoType (law s), twist_profile s h hk _ (iso s).some⟩)
      (fun s t hst => Subtype.ext ((eq s t).mpr hst))
  have hf : Function.Bijective f := by
    constructor
    · intro u v
      refine Quotient.inductionOn₂ u v ?_
      intro x y he
      exact Quotient.sound ((eq x y).mp (congrArg Subtype.val he))
    · rintro ⟨t, ht⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep t
      obtain ⟨s, ⟨e⟩⟩ := twist_complete a ht
      exact ⟨formClass s, Subtype.ext ((isoType_eq_iff _ _).mpr ⟨(iso s).some.trans e.symm⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- Der zweite Rang ist höchstens die Zahl der Monome xᵢxⱼ mit i ≤ j. -/
theorem class_two_dim (l : Law 2048) (hp : profile (isoType l) = [d,k]) :
    k ≤ Fintype.card (Pair d) := by
  obtain ⟨s, _⟩ := twist_complete l hp
  simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] using
    s.property.fintype_card_le_finrank

theorem class_two_vanish (h : Fintype.card (Pair d) < k) : profileCount [d,k] = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨⟨t, ht⟩⟩ := (Nat.card_pos_iff.mp hp).1
  obtain ⟨l, rfl⟩ := Quotient.exists_rep t
  exact h.not_ge (class_two_dim l ht)

theorem omitted_two : profileCount [2,9] = 0 ∧ profileCount [3,8] = 0 :=
  ⟨class_two_vanish (by decide), class_two_vanish (by decide)⟩

end Gruppen2048.Binary
