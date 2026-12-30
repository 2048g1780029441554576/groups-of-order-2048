module

public import Gruppen2048.QuarticFlatJointSieve
public import Gruppen2048.QuarticFlatJointFlags

/-! Applying the joint inclusion and exclusion formula to a fixed flag, radical action and marks. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

variable {C : Covec d}

open Incidence Module

abbrev Solutions (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k) (M : Marks d k) :=
  {z : Rows d k × X.val // Congruent g X z.1 K ∧ partialLaw C (expand (markArray M z.1)) ∧
    changeCoeffs g 1 (z.1 (squareVec M) + z.2.val) = z.1 (squareVec M) + z.2.val}

def small (z : Solutions g C X K M) := X.val.comap z.val.1

noncomputable def big (z : Solutions g C X K M) := (supportSpace g C M).comap z.val.1

theorem small_le_big (h : X.val ≤ LinearMap.range (Pairing.pureLinear C)) (z : Solutions g C X K M) :
    small z ≤ big z := by
  intro x hx
  obtain ⟨l,hl⟩ := h hx
  apply Submodule.mem_comap.mpr
  apply Submodule.mem_sup_right
  refine ⟨0,fun v hv => ?_⟩
  rw [← hl,Scalar.pure,hv]
  simp

theorem stable_small (h : FloorStable g X) (z : Solutions g C X K M) :
    ∀ x ∈ small z, Code.dual K x ∈ small z := by
  intro x hx
  have hh := X.val.sub_mem (h _ hx) (z.property.1 x)
  rw [sub_sub_cancel] at hh
  exact hh

theorem free_iff (z : Solutions g C X K M) : small z = ⊥ ↔ Free X z.val.1 := by
  rw [eq_bot_iff]
  exact ⟨fun h x hx => h hx,fun h x hx => h x hx⟩

noncomputable def solutions_equiv (g : BasisChange d) (C : Covec d) (X : Floor d r)
    (K : BasisChange k) (M : Marks d k) :
    {z : Solutions g C X K M // small z = ⊥} ≃ Σ q : Valid g C X K M, LiftRows g X M q.val where
  toFun z := ⟨⟨z.val.val.1,(free_iff z.val).mp z.property,z.val.property.1,z.val.property.2.1⟩,
    z.val.val.2,z.val.property.2.2⟩
  invFun u := ⟨⟨(u.1.val,u.2.val),u.1.property.2.1,u.1.property.2.2,u.2.property⟩,
    (free_iff _).mpr u.1.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def filtered (g : BasisChange d) (C : Covec d) (X : Floor d r)
    (K : BasisChange k) (M : Marks d k) (xs : List (Term k)) :=
  countTerms (A := Solutions g C X K M) small big (2 ^ finrank F (Coeffs d ⧸ supportSpace g C M)) xs

theorem sieve_rows {pos neg : List (Term k)} (s : Sieve K pos neg)
    (h : X.val ≤ LinearMap.range (Pairing.pureLinear C)) (hs : FloorStable g X) (M : Marks d k) :
    filtered g C X K M pos = 2 ^ k * contribution g C X K M + filtered g C X K M neg := by
  rw [filtered,filtered,sieve_count s _ _ _ (small_le_big h) (stable_small hs)]
  apply congrArg (· + _)
  let E := solutions_equiv g C X K M
  rw [tally_equiv E _ (fun z => 2^k * weight g C M z.1.val) (fun z => ?_)]
  · rw [tally_sigma,contribution,← mul_tally]
    apply tally_congr
    intro q
    change tally (fun _ : LiftRows g X M q.val => 2^k * weight g C M q.val) = _
    rw [tally_const]
    ring
  change Nat.card (big z.val) * 2 ^ finrank F (Coeffs d ⧸ supportSpace g C M) =
    2 ^ k * weight g C M z.val.val.1
  exact (fourier (supportSpace g C M) z.val.val.1).symm

end Gruppen2048.Binary.Fourth.Flat.Joint
