module

public import Gruppen2048.CubicSmallVerified

/-! Count surjections from the universal last layer. Every plane has
exactly one such presentation for each ordered basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Wide.Three Support

variable {d e t h : ℕ} {s : Family d e}

abbrev Map (t h : ℕ) := Vec t →ₗ[F] Vec h
abbrev Onto (t h : ℕ) := {p : Map t h // Function.Surjective p}

variable (T : Universal s t)

def action (p : Map t h) : ActionData d e h where
  toFun x := p.comp (T.B x)
  map_add' x y := by rw [map_add,LinearMap.comp_add]
  map_smul' c x := by rw [map_smul,LinearMap.comp_smul,RingHom.id_apply]

theorem compat (p : Map t h) : Compatible s (p.comp T.S) (action T p) := by
  intro x y
  have hh := congrArg p (T.ok x y)
  rw [p.map_add,p.map_add,map_zero] at hh
  exact hh

theorem full (p : Onto t h) : Full (p.val.comp T.S) (action T p.val) := by
  rw [full_iff_solve,injective_iff_map_eq_zero]
  intro f hf
  have hz : f.comp p.val = 0 :=
    (injective_iff_map_eq_zero _).mp ((full_iff_solve T.S T.B).mp T.full) _ hf
  refine LinearMap.ext fun v => ?_
  obtain ⟨x,rfl⟩ := p.property v
  exact LinearMap.congr_fun hz x

def pairOf (p : Onto t h) : SolvePairs s h :=
  ⟨(p.val.comp T.S,action T p.val),compat T _,full T p⟩

noncomputable def model (p : Onto t h) := ofPair (pairOf T p)

theorem presentation (U : Planes s h) :
    ∃ p : Onto t h, solveRange (pairOf T p) = U.val := by
  obtain ⟨p,hS,hB⟩ := Shift.factor T (pair U)
  have hp : Function.Surjective p := by
    intro v
    have hle : AddSubgroup.closure (Set.range (datum U).S ∪
        {z | ∃ x w, (datum U).B x w = z}) ≤ p.toAddMonoidHom.range := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ (⟨w,rfl⟩ | ⟨x,w,rfl⟩)
      · exact ⟨_,(hS w).symm⟩
      · exact ⟨_,(hB x w).symm⟩
    rw [show AddSubgroup.closure (Set.range (datum U).S ∪
      {z | ∃ x w, (datum U).B x w = z}) = ⊤ from (datum U).full] at hle
    exact hle (AddSubgroup.mem_top v)
  refine ⟨⟨p,hp⟩,?_⟩
  rw [← pair_range U,solveRange_eq_iff]
  exact ⟨1,fun v => (hS v).symm,fun x v => (hB x v).symm⟩

def rotate (Z : First h) (p : Onto t h) : Onto t h :=
  ⟨Z.toLinearMap.comp p.val,Z.surjective.comp p.property⟩

theorem rotate_range (p : Onto t h) (Z : First h) :
    solveRange (pairOf T (rotate Z p)) = solveRange (pairOf T p) :=
  ((solveRange_eq_iff _ _).mpr ⟨Z,fun _ => rfl,fun _ _ => rfl⟩).symm

theorem covers (h : ℕ) :
    ∃ E : (Planes s h × First h) ≃ Onto t h,
      ∀ a, solveRange (pairOf T (E a)) = a.1.val := by
  choose p hp using fun U : Planes s h => presentation T U
  let f (a : Planes s h × First h) := rotate a.2 (p a.1)
  have hf (a : Planes s h × First h) : solveRange (pairOf T (f a)) = a.1.val :=
    (rotate_range T _ _).trans (hp a.1)
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨U,Z⟩ ⟨V,Y⟩ he
      have hu : U = V := Subtype.ext ((hf (U,Z)).symm.trans (by rw [he,hf]))
      subst V
      have hz : Z = Y := by
        refine LinearEquiv.ext fun v => ?_
        obtain ⟨w,rfl⟩ := (p U).property v
        exact congrArg (fun b : Onto t h => b.val w) he
      rw [hz]
    · intro q
      let U : Planes s h := ⟨solveRange (pairOf T q),solveRange_finrank _⟩
      obtain ⟨Z,hS,hB⟩ := (solveRange_eq_iff (pairOf T (p U)) (pairOf T q)).mp (hp U)
      exact ⟨(U,Z),Subtype.ext (solve_values_ext T.full hS hB)⟩
  exact ⟨Equiv.ofBijective f hb,hf⟩

theorem multiplicity (P : parent s) [Fintype (Onto t h)] :
    (∑ p : Onto t h, score (model T p) P.val) = parentScore h P * frames h h := by
  let := finite_basis h
  let := Fintype.ofFinite (First h)
  let := Fintype.ofFinite (Planes s h)
  obtain ⟨E,hE⟩ := covers T h
  rw [← E.sum_comp (fun p => score (model T p) P.val),Fintype.sum_prod_type,
    parentScore,Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  have he (Z : First h) : score (model T (E (U,Z))) P.val = score (datum U) P.val :=
    (score_pair U _ (hE (U,Z)) P.val).symm
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    basis_count,nsmul_eq_mul,Nat.cast_id,mul_comm]

#print axioms multiplicity

end Gruppen2048.Binary.Third.Small.Inter
