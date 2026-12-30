module

public import Gruppen2048.CubicWideTransport

/-! A parent of dimension r counts the extensions with precisely that
support. A single representative list may contain several dimensions. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r h : ℕ}

noncomputable def extensionMass (a : Base d r h) (e : ℕ) : ℕ :=
  ∑ᶠ i : Types d e h, Nat.card (Transport a i.out.1)

noncomputable def supportTotal (s : Family d r) (e h : ℕ) : ℕ :=
  (∑ᶠ U : Planes s h, extensionMass (forget (datum U)) e) / Nat.card (parent s)

theorem toRows_card (s : Family d r) (E : Submodule F (Coeffs d)) (p : ToRows s E) :
    Nat.card (ToRows s E) = Nat.card (parent s) := by
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨p.val⁻¹*g.val,by
      change movedSpace _ _ = _
      rw [movedSpace_mul,g.property]
      exact (congrArg (movedSpace p.val⁻¹) p.property.symm).trans (by
        rw [← movedSpace_mul,inv_mul_cancel,movedSpace_one])⟩
    invFun := fun g => ⟨p.val*g.val,by
      rw [movedSpace_mul,show movedSpace g.val (middleSpace s) = middleSpace s from g.property,
        p.property]⟩
    left_inv := fun _ => Subtype.ext (mul_inv_cancel_left _ _)
    right_inv := fun _ => Subtype.ext (inv_mul_cancel_left _ _) }

open scoped Classical in
theorem supportTotal_eq (s : Family d r) (e h : ℕ) [Fintype (Types d e h)] :
    supportTotal s e h = ∑ i : Types d e h,
      if Nonempty (ToRows s i.out.1.rows) then 1 else 0 := by
  let : Fintype (Planes s h) := Fintype.ofFinite _
  have he (E : Submodule F (Coeffs d)) :
      Nat.card (ToRows s E) = (if Nonempty (ToRows s E) then 1 else 0) * Nat.card (parent s) := by
    split
    · next hp => rw [toRows_card s E hp.some,one_mul]
    · next hp =>
        have : IsEmpty (ToRows s E) := not_nonempty_iff.mp hp
        rw [Nat.card_of_isEmpty,zero_mul]
  simp only [supportTotal,extensionMass,finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  simp only [transport_sum,he,← Finset.sum_mul,Nat.mul_div_cancel _ (Nat.card_pos (α := parent s))]

theorem profile_supports (hs : d+e+h = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    {I : Type} [Fintype I] {rank : I → ℕ} (s : (i : I) → Family d (rank i))
    (hc : ∀ b : Base d e h, ∃! i, Nonempty (ToRows (s i) b.rows)) :
    profileCount [d,e,h] = ∑ i, supportTotal (s i) e h := by
  classical
  let : Fintype (Types d e h) := Fintype.ofFinite _
  have hcard : Nat.card (Types d e h) = ∑ _j : Types d e h, (1 : ℕ) := by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  rw [profile_types hs hd he hh,hcard]
  simp only [supportTotal_eq]
  rw [Finset.sum_comm (f := fun i j =>
    if Nonempty (ToRows (s i) (j : Types d e h).out.1.rows) then 1 else (0 : ℕ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i,hi,hu⟩ := hc j.out.1
  rw [Finset.sum_eq_single i,ite_eq_left hi]
  · intro k _ hne
    exact ite_eq_right (fun hk => hne (hu k hk))
  · simp

#print axioms profile_supports

end Gruppen2048.Binary.Third.Wide
