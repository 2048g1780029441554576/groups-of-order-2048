module

public import Gruppen2048.CubicIntrinsic
public import Gruppen2048.CubicTensorSpace
public import Gruppen2048.CubicSolve
public import Gruppen2048.CubicRank

/-! Independent families of cubic tensors with a common middle space.
The middle basis is redundant at every height. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e h : ℕ}

abbrev LastDual (h : ℕ) := Module.Dual F (Vec h)
abbrev Changes (d h : ℕ) := First d × First h

structure Base (d e h : ℕ) where
  t : LastDual h →ₗ[F] TensorFn d
  E : Submodule F (Coeffs d)
  dim : Module.finrank F E = e
  inside : ∀ f, tensorIn (t f) E
  law : ∀ f, tensorLaw (t f)
  inj : Function.Injective t

theorem Base.ext {a b : Base d e h} (ht : a.t = b.t) (hE : a.E = b.E) : a = b := by
  cases a
  cases b
  simp only at ht hE
  subst_vars
  rfl

/-- All the rows of the family, including their linear combinations. -/
def Base.rows (a : Base d e h) : Submodule F (Coeffs d) :=
  ⨆ f, tensorRows (a.t f)

theorem Base.rows_le (a : Base d e h) : a.rows ≤ a.E :=
  iSup_le fun f => ((tensor_in_iff _ _).mp (a.inside f)).2

theorem Base.rank (a : Base d e h) : Module.finrank F (LinearMap.range a.t) = h := by
  rw [LinearMap.finrank_range_of_inj a.inj,Subspace.dual_finrank_eq,
    Module.finrank_pi,Fintype.card_fin]

def tensorMap (s : Family d e) : Scalars d e →ₗ[F] TensorFn d where
  toFun p := tensorFn s p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensorMap_injective (s : Family d e) : Function.Injective (tensorMap s) := by
  rintro ⟨S,B⟩ ⟨S',B'⟩ he
  obtain ⟨hs,hb⟩ := tensor_factor_unique s S S' B B' he
  exact Prod.ext hs hb

def forget (A : Datum d e h) : Base d e h where
  t := (tensorMap A.s).comp (solvePair A.S A.B)
  E := middleSpace A.s
  dim := middle_finrank A.s
  inside _ := tensor_inside _ _ _
  law f := (tensor_law_iff _ _ _).mpr ((compatible_iff_solve _ _ _).mp A.ok f)
  inj := (tensorMap_injective A.s).comp ((full_iff_solve _ _).mp A.full)

theorem forget_fst (A : Datum d e h) (f : LastDual h) (x y : Vec d) :
    ((forget A).t f x).1 y = f (A.B y (quad A.s x)) := rfl

theorem forget_snd (A : Datum d e h) (f : LastDual h) (x : Vec d) :
    ((forget A).t f x).2 = f (A.S (quad A.s x)) := rfl

theorem forget_onto : Function.Surjective (forget (d := d) (e := e) (h := h)) := by
  intro a
  obtain ⟨s,hs⟩ := middle_all a.E a.dim
  have hex (f : LastDual h) : ∃ p, tensorMap s p = a.t f := by
    obtain ⟨S,B,hp⟩ := tensor_factor s _ (hs.symm ▸ a.inside f)
    exact ⟨(S,B),hp.symm⟩
  choose r hr using hex
  let k : LastDual h →ₗ[F] Scalars d e :=
    { toFun := r
      map_add' := fun f g => tensorMap_injective s (by rw [hr,map_add,map_add,hr,hr])
      map_smul' := fun c f => tensorMap_injective s (by
        rw [hr,map_smul,map_smul,hr,RingHom.id_apply]) }
  obtain ⟨⟨S,B⟩,hp⟩ := (solveEquiv d e h).surjective k
  have he : (tensorMap s).comp (solvePair S B) = a.t := by
    rw [show solvePair S B = k from hp]
    exact LinearMap.ext hr
  have hc : Compatible s S B := by
    refine (compatible_iff_solve _ _ _).mpr fun f => (tensor_law_iff _ _ _).mp ?_
    have ht := a.law f
    rw [← he] at ht
    exact ht
  have hf : Full S B := by
    refine (full_iff_solve _ _).mpr fun f g hfg => a.inj ?_
    rw [← he,LinearMap.comp_apply,LinearMap.comp_apply,hfg]
  exact ⟨⟨s,S,B,hc,hf⟩,Base.ext he hs⟩

instance baseFinite (d e h : ℕ) : Finite (Base d e h) :=
  Finite.of_surjective _ forget_onto

def moveTensor (P : First d) : TensorFn d →ₗ[F] TensorFn d where
  toFun := tensorMove P
  map_add' t u := funext fun x => map_add (pullPair P) (t (P.symm x)) (u (P.symm x))
  map_smul' c t := funext fun x => (pullPair P).map_smul c (t (P.symm x))

def move (g : Changes d h) (a : Base d e h) : Base d e h where
  t := (moveTensor g.1).comp (a.t.comp (Module.Dual.transpose g.2.toLinearMap))
  E := movedSpace g.1 a.E
  dim := (movedSpace_dim _ _).trans a.dim
  inside _ := tensorMove_inside _ (a.inside _)
  law _ := tensorMove_law _ (a.law _)
  inj := by
    intro f k he
    have hh := congrArg (tensorMove g.1⁻¹) he
    change tensorMove _ (tensorMove g.1 (a.t (f.comp g.2.toLinearMap))) =
      tensorMove _ (tensorMove g.1 (a.t (k.comp g.2.toLinearMap))) at hh
    rw [tensorMove_inv_left,tensorMove_inv_left] at hh
    refine LinearMap.ext fun x => ?_
    obtain ⟨z,rfl⟩ := g.2.surjective x
    exact LinearMap.congr_fun (a.inj hh) z

instance action (d e h : ℕ) : MulAction (Changes d h) (Base d e h) where
  smul := move
  one_smul a := Base.ext (LinearMap.ext fun f => tensorMove_one (a.t f)) (movedSpace_one a.E)
  mul_smul g k a := Base.ext (LinearMap.ext fun f =>
    tensorMove_mul g.1 k.1 (a.t (f.comp (g.2*k.2).toLinearMap)))
    (movedSpace_mul g.1 k.1 a.E)

theorem move_apply (a : Base d e h) (g : Changes d h) (f : LastDual h) :
    (g • a).t f = tensorMove g.1 (a.t (f.comp g.2.toLinearMap)) := rfl

theorem move_iff (A D : Datum d e h) (g : Changes d h) :
    g • forget A = forget D ↔ ∃ Q : First e, A.Admits D (g.1,Q,g.2) := by
  constructor
  · intro hm
    have hmE : movedSpace g.1 (middleSpace A.s) = middleSpace D.s :=
      congrArg Base.E hm
    obtain ⟨Q,hQ⟩ := (middle_match_iff _ _ _).mp hmE
    have ht (f : LastDual h) (x : Vec d) :
        pullPair g.1 ((forget A).t (f.comp g.2.toLinearMap) x) =
          (forget D).t f (g.1 x) := by
      have hh := congrArg (fun a : Base d e h => a.t f (g.1 x)) hm
      simp only [move_apply,tensorMove,LinearEquiv.symm_apply_apply] at hh
      exact hh
    have hS : g.2.toLinearMap.comp A.S = D.S.comp Q.toLinearMap := by
      refine middleMatch_ext A.s _ _ fun x => funext fun i => ?_
      simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hQ]
      exact congrArg Prod.snd (ht (LinearMap.proj i) x)
    have hB (y : Vec d) :
        g.2.toLinearMap.comp (A.B y) = (D.B (g.1 y)).comp Q.toLinearMap := by
      refine middleMatch_ext A.s _ _ fun x => funext fun i => ?_
      simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hQ]
      have hh := LinearMap.congr_fun (congrArg Prod.fst (ht (LinearMap.proj i) x)) (g.1 y)
      change (g.2 (A.B (g.1.symm (g.1 y)) (quad A.s x))) i = _ at hh
      rw [LinearEquiv.symm_apply_apply] at hh
      exact hh
    exact ⟨Q,⟨hQ,LinearMap.congr_fun hS,fun y => LinearMap.congr_fun (hB y)⟩⟩
  · rintro ⟨Q,hg⟩
    have hq : ∀ x, Q (quad A.s x) = quad D.s (g.1 x) := hg.quad_eq
    have hs : ∀ w, g.2 (A.S w) = D.S (Q w) := hg.square_eq
    have hb : ∀ y w, g.2 (A.B y w) = D.B (g.1 y) (Q w) := hg.action_eq
    refine Base.ext (LinearMap.ext fun f => ?_)
      ((middle_match_iff _ _ _).mpr ⟨Q,hq⟩)
    rw [move_apply]
    funext x
    refine Prod.ext (LinearMap.ext fun y => ?_) ?_
    · change f (g.2 (A.B (g.1.symm y) (quad A.s (g.1.symm x)))) =
        f (D.B y (quad D.s x))
      rw [hb,hq,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    · change f (g.2 (A.S (quad A.s (g.1.symm x)))) = f (D.S (quad D.s x))
      rw [hs,hq,LinearEquiv.apply_symm_apply]

#print axioms forget_onto
#print axioms move_iff

end Gruppen2048.Binary.Third.Wide
