module

public import Gruppen2048.ChainSystem

/-! # Anzahl der Lösungen zu festen Marken -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ}

theorem prod_rank {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [Module.Finite F X] [Module.Finite F Y]
    (A : Submodule F (X × Y)) : Module.finrank F A =
      Module.finrank F (A.map (LinearMap.fst F X Y)) + Module.finrank F (A.comap (LinearMap.inr F X Y)) := by
  let f : A →ₗ[F] X := (LinearMap.fst F X Y).domRestrict A
  have h1 : LinearMap.range f = A.map (LinearMap.fst F X Y) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨a.1,a.2,rfl⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩
  let g : A.comap (LinearMap.inr F X Y) →ₗ[F] LinearMap.ker f :=
    { toFun := fun y => ⟨⟨(0,y.1),y.2⟩,rfl⟩
      map_add' := fun a b => Subtype.ext (Subtype.ext (Prod.ext (add_zero 0).symm rfl))
      map_smul' := fun a b => Subtype.ext (Subtype.ext (Prod.ext (smul_zero a).symm rfl)) }
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      have := congrArg (fun z : LinearMap.ker f => z.1.1.2) h
      exact Subtype.ext this
    · rintro ⟨⟨⟨x,y⟩,h⟩,h0⟩
      have hx : x = 0 := h0
      subst hx
      exact ⟨⟨y,h⟩,rfl⟩
  have := f.finrank_range_add_finrank_ker
  rw [h1,← (LinearEquiv.ofBijective g hg).finrank_eq] at this
  exact this.symm

theorem split_rank {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Module.Finite F X] [Module.Finite F Y] (A : Submodule F X) (B : Submodule F Y) :
    Module.finrank F (A.prod B) = Module.finrank F A + Module.finrank F B := by
  rw [prod_rank]
  have h1 : (A.prod B).map (LinearMap.fst F X Y) = A := by
    ext x
    exact ⟨fun ⟨z,h,e⟩ => e ▸ h.1,fun h => ⟨(x,0),⟨h,B.zero_mem⟩,rfl⟩⟩
  have h2 : (A.prod B).comap (LinearMap.inr F X Y) = B := by
    ext x
    exact ⟨fun h => h.2,fun h => ⟨A.zero_mem,h⟩⟩
  rw [h1,h2]

variable (P : First d) (C b u : Covec d)

/-- Lösungen (q,τ,x) mit q ∈ E. -/
noncomputable def sol (E : Submodule F (Coeffs d)) : Submodule F (Small d) :=
  (((E.prod (⊤ : Submodule F (Covec d × F))).prod (⊤ : Submodule F (Coeffs d))) ⊓ LinearMap.ker (system P C b u)).map
    (LinearMap.fst F _ _)

theorem mem_sol (E : Submodule F (Coeffs d)) (q : Coeffs d) (t : Covec d) (x : F) :
    (q,t,x) ∈ sol P C b u E ↔ q ∈ E ∧ q + changeCoeffs P 1 q + x • lineForm C b = 0 ∧
      t + pullForm P t + x • u = 0 ∧
      ∃ o, lawMap d (fill (u,0) q + fill (t,0) (lineForm C b) + fill (C,1) o) = 0 := by
  constructor
  · rintro ⟨⟨⟨q',t',x'⟩,o⟩,⟨⟨⟨h1,_⟩,_⟩,h2⟩,h3⟩
    have h3' : (q',t',x') = (q,t,x) := h3
    simp only [Prod.mk.injEq] at h3'
    obtain ⟨rfl,rfl,rfl⟩ := h3'
    replace h2 : system P C b u ((q',t',x'),o) = 0 := h2
    rw [system_apply] at h2
    exact ⟨h1,congrArg (fun z : Out d => z.2.1) h2,congrArg (fun z : Out d => z.2.2) h2,o,congrArg Prod.fst h2⟩
  · rintro ⟨h1,h2,h3,o,h4⟩
    refine ⟨((q,t,x),o),⟨⟨⟨h1,trivial⟩,trivial⟩,?_⟩,rfl⟩
    change system P C b u ((q,t,x),o) = 0
    rw [system_apply,h2,h3,h4]; rfl

/-- Das kubische Gesetz als lineare Bedingung. -/
theorem law_expand (a : ArrayQ d) : lawMap d a = 0 ↔ tensorLaw (expand a) := by
  rw [law_system,Prod.ext_iff]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨fun i j => congrFun h1 (i,j),fun i j k h g => congrFun h2 ⟨(i,j,k),h,g⟩⟩
  · rintro ⟨h1,h2⟩
    exact ⟨funext fun p => h1 p.1 p.2,funext fun t => h2 _ _ _ t.2.1 t.2.2⟩

/-- Die Lösungen mit q = τ = 0. -/
theorem free_middle (o : Coeffs d) : lawMap d (fill (C,1) o) = 0 ↔ o ∈ LinearMap.range (lineLinear C) := by
  rw [law_expand]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := tensorLaw_line C _ h (expand_inside _) (fun x => by
      rw [fill_expand]
      change toField (diag o x) • C = (toField (diag o x) * 1) • C
      rw [mul_one])
    refine ⟨c,Third.diag_injective (funext fun x => toField_inj ?_)⟩
    have h1 := congrArg Prod.snd (congrFun hc x)
    rw [fill_expand,lineTensor_snd] at h1
    rw [lineLinear_apply,lineForm_diag,toField_from,← h1]
    exact mul_one (toField (diag o x))
  · rintro ⟨c,rfl⟩
    have : expand (fill (C,1) (lineLinear C c)) = lineTensor C c := funext fun x => by
      rw [fill_expand,lineLinear_apply,lineForm_diag,toField_from]; rfl
    rw [this]; exact lineTensor_law C c

theorem sol_rank (E : Submodule F (Coeffs d)) :
    Module.finrank F (sol P C b u E) + Module.finrank F (LinearMap.range (lineLinear C)) +
      Module.finrank F (((E.prod (⊤ : Submodule F (Covec d × F))).prod (⊤ : Submodule F (Coeffs d))).map (system P C b u)) =
    Module.finrank F E + (d + 1) + Module.finrank F (Coeffs d) := by
  let U := (E.prod (⊤ : Submodule F (Covec d × F))).prod (⊤ : Submodule F (Coeffs d))
  have h1 := prod_rank (U ⊓ LinearMap.ker (system P C b u))
  have h2 : (U ⊓ LinearMap.ker (system P C b u)).comap (LinearMap.inr F _ _) = LinearMap.range (lineLinear C) := by
    ext o
    rw [← free_middle]
    constructor
    · rintro ⟨_,h⟩
      have h3 : system P C b u ((0,0,0),o) = 0 := h
      rw [system_apply] at h3
      have h4 : lawMap d _ = 0 := congrArg Prod.fst h3
      rw [map_zero,zero_add] at h4
      have h5 : fill ((0,0) : Target d) (lineForm C b) = 0 := funext fun p => smul_zero _
      have h6 : fill ((0 : Covec d),(0:F)) (lineForm C b) + fill (C,1) o = fill (C,1) o := by rw [h5,zero_add]
      exact h6 ▸ h4
    · intro h
      refine ⟨⟨⟨E.zero_mem,trivial⟩,trivial⟩,?_⟩
      change system P C b u ((0,0,0),o) = 0
      have h5 : fill ((0,0) : Target d) (lineForm C b) = 0 := funext fun p => smul_zero _
      have h7 : pullForm P (0 : Covec d) = 0 := rfl
      rw [system_apply,map_zero,zero_add,h5,zero_add,h,map_zero,zero_smul,zero_smul,h7]
      simp
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := F) (V := U) (V₂ := Out d) ((system P C b u).domRestrict U)
  have h4 : LinearMap.range ((system P C b u).domRestrict U) = U.map (system P C b u) := LinearMap.range_domRestrict _ _
  have h5 : Module.finrank F (LinearMap.ker ((system P C b u).domRestrict U)) =
      Module.finrank F ↥(U ⊓ LinearMap.ker (system P C b u)) := by
    rw [LinearMap.ker_domRestrict,← Submodule.map_comap_subtype,Submodule.finrank_map_subtype_eq]
  have h6 : Module.finrank F U = Module.finrank F E + (d+1) + Module.finrank F (Coeffs d) := by
    rw [split_rank,split_rank,finrank_top,finrank_top,Module.finrank_prod,Subspace.dual_finrank_eq,
      Module.finrank_fin_fun,Module.finrank_self]
  rw [h2] at h1
  rw [h4,h5,h6,h1] at h3
  refine Eq.trans ?_ h3
  change Module.finrank F ((U ⊓ LinearMap.ker (system P C b u)).map (LinearMap.fst F _ _)) + _ + _ = _
  rw [add_comm]

end Gruppen2048.Chain.Cell
