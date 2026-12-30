module

public import Gruppen2048.QuarticFlatWeights
public import Gruppen2048.CubicPlaneBasis

/-! Stable binary planes and their nonzero vectors. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {D : V →ₗ[F] V} {x y : V}

def Regular (D : V →ₗ[F] V) := ∀ x, D x = x → x = 0

abbrev Plane (D : V →ₗ[F] V) :=
  {J : Submodule F V // Module.finrank F J = 2 ∧ ∀ x ∈ J, D x ∈ J}

abbrev Through (D : V →ₗ[F] V) (x : V) := {J : Plane D // x ∈ J.val}

abbrev Opp (J : Submodule F V) (x : V) := {y : V // y ∈ J ∧ y ≠ 0 ∧ y ≠ x}

noncomputable def degree (J : Plane D) : ℕ := Nat.card (J.val ⊓ LinearMap.ker D : Submodule F V)

theorem plane_card (J : Plane D) : Nat.card J.val = 4 := by
  rw [Module.natCard_eq_pow_finrank (K := F),J.property.1,Nat.card_zmod]
  rfl

theorem without_zero (J : Submodule F V) :
    Nat.card {y : V // y ∈ J ∧ y ≠ 0} + 1 = Nat.card J := by
  let e : {a : J // a.val ≠ 0} ≃ {y : V // y ∈ J ∧ y ≠ 0} :=
    ⟨fun a => ⟨_,a.val.property,a.property⟩,fun a => ⟨⟨_,a.property.1⟩,a.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := card_split (fun a : J => a.val = 0)
  rw [card_only (fun a : J => a.val = 0) (0 : J) (fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩),Nat.card_congr e] at h
  exact (add_comm _ _).trans h.symm

theorem opp_card {J : Submodule F V} (hx : x ≠ 0) (h : x ∈ J) :
    Nat.card (Opp J x) + 2 = Nat.card J := by
  let A := {y : V // y ∈ J ∧ y ≠ 0}
  let e : {a : A // a.val ≠ x} ≃ Opp J x :=
    ⟨fun a => ⟨_,a.val.property.1,a.val.property.2,a.property⟩,
      fun a => ⟨⟨_,a.property.1,a.property.2.1⟩,a.property.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hs := card_split (fun a : A => a.val = x)
  rw [card_only _ (⟨x,h,hx⟩ : A) (fun _ => Subtype.ext_iff.symm),Nat.card_congr e] at hs
  have hz : Nat.card A + 1 = Nat.card J := without_zero J
  omega

theorem pair_dim (hx : x ≠ 0) (hy : y ≠ 0) (he : y ≠ x) :
    Module.finrank F (Submodule.span F ({x,y} : Set V)) = 2 := by
  have hn : y ∉ Submodule.span F ({x} : Set V) := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    rcases scalar_cases c with rfl|rfl
    · exact hy (hc.symm.trans (zero_smul _ _))
    exact he (hc.symm.trans (one_smul _ _))
  rw [planeBasis_span_swap,Submodule.span_insert,sup_comm,Submodule.finrank_sup_span_singleton hn,
    finrank_span_singleton hx]

theorem pair_eq {J : Plane D} (hx : x ≠ 0) (h : x ∈ J.val) (hy : y ∈ J.val)
    (hy0 : y ≠ 0) (he : y ≠ x) : Submodule.span F ({x,y} : Set V) = J.val :=
  Submodule.eq_of_le_of_finrank_eq (planeBasis_span_le h hy)
    ((pair_dim hx hy0 he).trans J.property.1.symm)

theorem pair_mem {J : Plane D} (hx : x ≠ 0) (h : x ∈ J.val) (hy : y ∈ J.val)
    (hy0 : y ≠ 0) (he : y ≠ x) {z : V} (hz : z ∈ J.val) :
    z = 0 ∨ z = x ∨ z = y ∨ z = x+y := by
  rw [← pair_eq hx h hy hy0 he] at hz
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  rcases scalar_cases a with rfl|rfl <;> rcases scalar_cases b with rfl|rfl <;>
    simp only [zero_smul,one_smul,zero_add,add_zero,true_or,or_true]

def makePlane (hx : x ≠ 0) (hy : y ≠ 0) (he : y ≠ x)
    (h : D x ∈ Submodule.span F ({x,y} : Set V))
    (h' : D y ∈ Submodule.span F ({x,y} : Set V)) : Plane D :=
  ⟨_,pair_dim hx hy he,show Submodule.span F ({x,y} : Set V) ≤
    (Submodule.span F ({x,y} : Set V)).comap D from planeBasis_span_le h h'⟩

end Gruppen2048.Binary.Fourth.Flat.Incidence
