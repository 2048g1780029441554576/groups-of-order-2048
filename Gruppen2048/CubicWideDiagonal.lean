module

public import Gruppen2048.CubicWideChunks
public import Gruppen2048.CubicWidePrefix

/-! A cocycle for two products, with independent signs in the two coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Diagonal

open Pairing Layers Layers.Model

abbrev Id₂ := (LinearMap.id : Vec 2 →ₗ[F] Vec 2)

def mult : ActionData 2 2 2 :=
  (coordForm 0).smulRight (matrixUnit 0 0) + (coordForm 1).smulRight (matrixUnit 1 1)

theorem mult_at (x y : Vec 2) (i : Fin 2) : mult x y i = x i * y i := by
  fin_cases i <;> simp [mult,coordForm,matrixUnit,unit]

variable {d r n : ℕ}

structure Factors (r : ℕ) where
  u : Vec r →ₗ[F] Vec 2
  v : Vec r →ₗ[F] Vec 2

namespace Factors

variable (p : Factors r)

def form (x y : Vec r) : Vec 2 := fun i => p.u x i * p.v y i

def sign (x : Vec r) := p.u x + p.v x

def aux (x y : Vec r) : Vec 2 := fun i => p.form x y i * (1+p.v x i)

def lawTerm (x y : Vec r) := carrierPair Id₂ (p.form x y) (p.aux x y)

def B (L : Vec d →ₗ[F] Vec r) : ActionData d 2 2 :=
  mult.comp ((p.u + p.v).comp L)

theorem at_B (L : Vec d →ₗ[F] Vec r) (x : Vec d) (w : Vec 2) :
    p.B L x w = mult (p.sign (L x)) w := rfl

theorem law (L : Vec d →ₗ[F] Vec r) :
    (standardLayers Id₂).Law (p.B L) (fun x y => p.lawTerm (L x) (L y)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y z
    have hc : ∀ a b c e g : F,
        a*e + (a+c)*g = 0 + c*g + a*(e+g) ∧
        a*e*(1+b) + (a+c)*g*(1+(b+e)) + a*e*((a+c)*g) =
        (a+b)*(c*g) + c*g*(1+e) + 0*(c*g) + a*(e+g)*(1+b) + (0+c*g)*(a*(e+g)) := by
      decide +kernel
    dsimp only
    rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,at_B,map_add L,map_add L]
    apply carrier_ext <;> funext i
    · simp only [lawTerm,carrierBase_add,carrierBase_pair,standardLayers_inc,form,
        Pi.add_apply,Pi.zero_apply,map_add]
      exact (hc (p.u (L x) i) (p.v (L x) i) (p.u (L y) i) (p.v (L y) i)
        (p.v (L z) i)).1
    · simp only [lawTerm,carrierFibre_add,carrierBase_add,carrierBase_pair,
        carrierFibre_pair,standardLayers_inc,standardLayers_proj,carrierTwist,LinearMap.id_apply,
        aux,form,sign,Pi.add_apply,Pi.zero_apply,map_add p.u,map_add p.v,mult_at]
      exact (hc (p.u (L x) i) (p.v (L x) i) (p.u (L y) i) (p.v (L y) i)
        (p.v (L z) i)).2
  · intro x
    apply carrier_ext <;> funext i <;> simp [lawTerm,aux,form]
  · intro x
    apply carrier_ext <;> funext i <;> simp [lawTerm,aux,form]

theorem on_diag (x : Vec r) : p.lawTerm x x = carrierPair Id₂ (p.form x x) 0 := by
  refine carrier_ext rfl ?_
  funext i
  exact (show ∀ a b : F, a*b*(1+b) = 0 by decide +kernel) (p.u x i) (p.v x i)

end Factors

variable {s : Family d 2} {L : Vec d →ₗ[F] Vec r} {p : Factors r}

def Represents (s : Family d 2) (L : Vec d →ₗ[F] Vec r) (p : Factors r) :=
  ∀ x y, cross s x y = p.form (L x) (L y)

variable (h : Represents s L p)

include h in
theorem ok : Compatible s Id₂ (p.B L) :=
  compatible_of_cocycle (p.law L).cocycle fun x y => (h x y).symm

def pairOf (h : Represents s L p) : SolvePairs s 2 := by
  refine ⟨⟨Id₂,p.B L⟩,ok h,?_⟩
  rw [Full,eq_top_iff]
  intro v _
  exact AddSubgroup.subset_closure (Or.inl ⟨v,rfl⟩)

noncomputable def model (h : Represents s L p) := ofPair (pairOf h)

theorem unique (h : Represents s L p) (hd : Module.finrank F (solveSpace s) = 2) (P : parent s) :
    parentScore 2 P = score (model h) P.val := by
  let := Fintype.ofFinite (Planes s 2)
  let U : Planes s 2 := ⟨solveRange (pairOf h),solveRange_finrank _⟩
  have hu (T : Planes s 2) : T.val = ⊤ := by
    let : AddCommGroup (solveSpace s) :=
      @Submodule.addCommGroup F (Scalars d 2) _ Prod.instAddCommGroup _ (solveSpace s)
    apply Submodule.eq_of_le_of_finrank_le (S₁ := T.val) le_top
    rw [finrank_top,hd,T.property]
  unfold parentScore
  rw [Finset.sum_eq_single U]
  · exact score_pair U (pairOf h) rfl _
  · intro V _ hn
    exact (hn (Subtype.ext ((hu V).trans (hu U).symm))).elim
  · simp

#print axioms unique

end Gruppen2048.Binary.Third.Wide.Diagonal
