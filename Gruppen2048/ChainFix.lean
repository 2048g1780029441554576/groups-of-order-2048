module

public import Gruppen2048.ChainOrbit
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Fixpunkte auf den Klassen -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec F Pair diag bil columns pol)
open Gruppen2048.Binary.Third (Covec Coeffs First toField fromField changeCoeffs)

variable {d k : ℕ}

/-- Fixpunkte einer linearen Abbildung auf einem Quotienten. -/
theorem quotient_fixed {V : Type} [AddCommGroup V] [Module F V] [Finite V] (f : V →ₗ[F] V) (S : Submodule F V)
    (h : S ≤ S.comap f) :
    Nat.card {c : V ⧸ S // S.mapQ S f h c = c} =
      2 ^ Module.finrank F (V ⧸ (S ⊔ LinearMap.range (f - LinearMap.id))) := by
  let g : (V ⧸ S) →ₗ[F] (V ⧸ S) := S.mapQ S f h - LinearMap.id
  have h1 : Nat.card {c : V ⧸ S // S.mapQ S f h c = c} = Nat.card (LinearMap.ker g) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun c => by
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero])
  have h2 : LinearMap.range g = (LinearMap.range (f - LinearMap.id)).map S.mkQ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := S.mkQ_surjective y
      exact ⟨_,⟨y,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨S.mkQ y,rfl⟩
  have h3 := (Submodule.quotientQuotientEquivQuotientSup S (LinearMap.range (f - LinearMap.id))).finrank_eq
  have h4 := (LinearMap.range g).finrank_quotient_add_finrank
  have h5 := g.finrank_range_add_finrank_ker
  rw [← h2] at h3
  rw [h1,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,← h3]
  congr 1; omega

namespace Mark

/-- Das Gewicht einer festen Marke. -/
noncomputable def weight (M : Mark d k) (P : First d) : ℕ :=
  2 ^ Module.finrank F (Coeffs d ⧸ (M.slack ⊔ LinearMap.range (changeCoeffs P 1 - LinearMap.id)))

end Mark

instance markFinite : Finite (Mark d k) := by
  have : Finite (Covec d) := Module.finite_of_finite F
  have : Finite (Vec d →ₗ[F] Vec k →ₗ[F] F) := Module.finite_of_finite F
  exact Finite.of_injective (fun M : Mark d k => (M.C,M.b,M.tau,M.mu,M.q)) (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Mark.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

theorem coeffs_sub (a b : Coeffs d) : a - b = a + b := by
  rw [sub_eq_iff_eq_add,add_assoc,coeff_twice,add_zero]

abbrev FixedMark (g : First d × Turn k) := {M : Mark d k // M.Good ∧ g • M = M}

/-- Die Fixpunktzahl als gewichtete Summe über die festen Marken. -/
theorem fixed_sum (g : First d × Turn k) [Fintype (FixedMark g)] :
    Nat.card (MulAction.fixedBy (Classes d k) g) = ∑ M : FixedMark g, M.1.weight g.1 := by
  have hs : ∀ M : FixedMark g, M.1.slack ≤ M.1.slack.comap (changeCoeffs g.1 1) := by
    intro M c hc
    have := (Mark.slack_smul (M := M.1) g c).mpr hc
    rwa [M.2.2] at this
  let X := Σ M : FixedMark g, {c : Coeffs d ⧸ M.1.slack // M.1.slack.mapQ M.1.slack (changeCoeffs g.1 1) (hs M) c = c}
  have hX : Nat.card X = ∑ M : FixedMark g, M.1.weight g.1 := by
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun M _ => quotient_fixed _ _ _
  rw [← hX]
  have key : ∀ x : Pointed d k, g • Quotient.mk (sameClass d k) x = Quotient.mk (sameClass d k) x ↔
      g • x.1.1 = x.1.1 ∧ changeCoeffs g.1 1 x.2 + x.2 ∈ x.1.1.slack := by
    intro x
    rw [smul_mk]
    constructor
    · intro h
      have := Quotient.exact h
      exact ⟨congrArg Subtype.val this.1,this.2⟩
    · rintro ⟨a,b⟩; exact Quotient.sound ⟨Subtype.ext a,b⟩
  let f : X → MulAction.fixedBy (Classes d k) g := fun x =>
    ⟨Quotient.mk (sameClass d k) (⟨x.1.1,x.1.2.1⟩,Quotient.out x.2.1),(key _).mpr ⟨x.1.2.2,by
      have h := x.2.2
      have h1 : x.1.1.slack.mkQ (Quotient.out x.2.1) = x.2.1 := Quotient.out_eq _
      rw [← h1] at h
      have h2 := (Submodule.Quotient.eq _).mp h
      rwa [coeffs_sub] at h2⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · rintro ⟨M,c⟩ ⟨M',c'⟩ h
    have h1 := Quotient.exact (congrArg Subtype.val h)
    have e : M.1 = M'.1 := by
      have := congrArg Subtype.val h1.1
      exact this
    obtain rfl : M = M' := Subtype.ext e
    have h2 : Quotient.out c.1 + Quotient.out c'.1 ∈ M.1.slack := h1.2
    rw [← coeffs_sub] at h2
    have h3 := (Submodule.Quotient.eq _).mpr h2
    have h4 : c.1 = c'.1 := (Quotient.out_eq c.1).symm.trans (h3.trans (Quotient.out_eq c'.1))
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h4))
  · rintro ⟨y,hy⟩
    induction y using Quotient.inductionOn with | _ x => ?_
    obtain ⟨h1,h2⟩ := (key x).mp hy
    rw [← coeffs_sub] at h2
    refine ⟨⟨⟨x.1.1,x.1.2,h1⟩,⟨x.1.1.slack.mkQ x.2,(Submodule.Quotient.eq _).mpr h2⟩⟩,Subtype.ext (Quotient.sound ⟨rfl,?_⟩)⟩
    change Quotient.out (x.1.1.slack.mkQ x.2) + x.2 ∈ x.1.1.slack
    rw [← coeffs_sub]
    exact (Submodule.Quotient.eq _).mp (Quotient.out_eq (x.1.1.slack.mkQ x.2))

/-- Der Beitrag eines Elements der ersten Schicht. -/
noncomputable def contribution (k : ℕ) (P : First d) : ℕ :=
  Nat.card (Σ t : Turn k, MulAction.fixedBy (Classes d k) (P,t))

instance classFinite : Finite (Classes d k) := Quotient.finite _

theorem contribution_conj (k : ℕ) (P Q : First d) (h : IsConj P Q) : contribution k P = contribution k Q := by
  obtain ⟨s,rfl⟩ := isConj_iff.mp h
  refine Nat.card_congr (Equiv.sigmaCongrRight fun t => ?_)
  let g : First d × Turn k := (s,1)
  refine Equiv.subtypeEquiv (MulAction.toPerm g) fun v => ?_
  change (P,t) • v = v ↔ (s * P * s⁻¹,t) • (g • v) = g • v
  have e : ((s * P * s⁻¹,t) : First d × Turn k) = g * (P,t) * g⁻¹ := by
    refine Prod.ext rfl ?_
    change t = 1 * t * 1⁻¹
    rw [one_mul,inv_one,mul_one]
  rw [e,mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.toPerm g).injective.eq_iff.symm

/-- Die Zählung über Vertreter der Konjugationsklassen von GL(d,2). -/
theorem fall_burnside (d k : ℕ) {xs : List (First d × ℕ)} (hx : Binary.ClassList xs) :
    Nat.card (FallTypes 0 d k) * (Binary.frames d d * Nat.card (Turn k)) =
      (xs.map (fun x => x.2 * contribution k x.1)).sum := by
  classical
  have := Binary.finite_basis d
  let i1 : Fintype (Binary.BasisChange d) := Fintype.ofFinite _
  let i2 : Fintype (Turn k) := Fintype.ofFinite _
  let i3 : Fintype (Classes d k) := Fintype.ofFinite _
  let i4 : Fintype (MulAction.orbitRel.Quotient (First d × Turn k) (Classes d k)) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (First d × Turn k) (Classes d k)
  rw [fall_orbits,← Binary.basis_count,← hx.sum_eq _ (contribution_conj k),Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  rw [Fintype.card_prod] at h
  rw [← h,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [contribution,Nat.card_sigma]
  exact Finset.sum_congr rfl fun t _ => Nat.card_eq_fintype_card.symm

end Gruppen2048.Chain
