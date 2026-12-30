module

public import Gruppen2048.CubicSmallInterBasis

/-! For a fixed last-layer action, all the intertwiners have the same
constant columns. Project them out before the batched rank calculation. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Wide.Three Support

variable {V : Type} [AddCommGroup V] [Module F V] {n t h q m d e : ℕ}
    {Y : First t} {P : First d} {Z : First h} {rs gs zs : List ℕ}
    {ps : Places} {s : Family d e} {D : Codes} {tab : ℕ → ℕ × ℕ}

noncomputable def project (C : V ≃ₗ[F] Vec n) (xs : Fin n → ℕ) (m : ℕ) : V →ₗ[F] Vec m :=
  (combine (LinearEquiv.refl F (Vec m)) xs).comp C.toLinearMap

theorem project_apply (C : V ≃ₗ[F] Vec n) (xs : Fin n → ℕ)
    {v : V} {w : ℕ} (hv : C v = unpack n w) :
    project C xs m v = unpack m (applyBits (List.ofFn xs) w) := by
  rw [project,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hv,combine_word]
  rfl

def Projects (m : ℕ) (cs : List ℕ) (xs : Fin n → ℕ) : Prop :=
  n = boundedRank n cs + m ∧
  (∀ r ∈ cs, applyBits (List.ofFn xs) r = 0) ∧ boundedRank m (List.ofFn xs) = m

instance (m : ℕ) (cs : List ℕ) (xs : Fin n → ℕ) : Decidable (Projects m cs xs) := by
  unfold Projects
  infer_instance

theorem project_ok (C : V ≃ₗ[F] Vec n) {cs : List ℕ} {xs : Fin n → ℕ}
    (hp : Projects m cs xs) :
    Function.Surjective (project C xs m) ∧
      LinearMap.ker (project C xs m) = Submodule.span F (vectors C cs) := by
  have : Module.Finite F V := Module.Finite.equiv C.symm
  have hm : Submodule.span F (vectors C cs) ≤ LinearMap.ker (project C xs m) := by
    rw [Submodule.span_le]
    rintro c ⟨r,h,hc⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,project_apply C xs hc,hp.2.1 r h,unpack_zero]
  have hq : Module.finrank F (LinearMap.range (project C xs m)) = m := by
    rw [project,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,combine_rank,hp.2.2]
  have hh := (project C xs m).finrank_range_add_finrank_ker
  rw [hq,C.finrank_eq,Interval.finrank_vec_frames] at hh
  refine ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (hq.trans (Interval.finrank_vec_frames m).symm)),(Submodule.eq_of_le_of_finrank_eq hm ?_).symm⟩
  rw [← vectors_rank C]
  exact (Nat.add_left_cancel (hh.trans (hp.1.trans (add_comm _ _)))).symm

def constant (e h n : ℕ) (ps : Places) (rs gs zs : List ℕ) :=
  differences h n ps gs zs ++ rowWords e h n rs

theorem eliminate (A : Datum d e h) (g : A.stabilizer) (hf : ∃ x : A.space, g • x = x)
    (hp : GoodPlaces d n ps) (hr : SolveRows hp A.s rs)
    (hg : DualColumns g.val.1 gs) (hz : Encodes g.val.2.2 zs) {xs : Fin (h*n) → ℕ}
    (hx : Projects m (constant e h n ps rs gs zs) xs) :
    score A g.val.1 = 2^(m - Module.finrank F (Submodule.span F
      (Set.range fun j : Fin d × Fin e => project (codec hp h) xs m (shear A j.1 j.2)))) := by
  let π := project (codec hp h) xs m
  have hs : Function.Surjective π := (project_ok (codec hp h) hx).1
  have hk : LinearMap.ker π = Submodule.span F
      (vectors (codec hp h) (constant e h n ps rs gs zs)) := (project_ok _ hx).2
  rw [constant,vectors_append,Submodule.span_union,differences_span hp hg hz,
    rowWords_vectors (A := A) hp hr] at hk
  let W := Submodule.span F (Set.range fun j : Fin d × Fin e => shear A j.1 j.2)
  have he : Wide.system A g.val.1 g.val.2.2 = W ⊔ LinearMap.ker π := by
    rw [Wide.system,movement_span,Submodule.span_union,hk,← sup_assoc,sup_comm]
  have hh := Pairing.comap_dim π (W.map π)
  rw [Submodule.comap_map_eq,LinearMap.range_eq_top.mpr hs,sup_top_eq,finrank_top,
    Interval.finrank_vec_frames] at hh
  have hw : W.map π = Submodule.span F
      (Set.range fun j : Fin d × Fin e => π (shear A j.1 j.2)) := by
    unfold W
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  rw [Wide.score_eq A g,term_fixed A g hf,he,← hw]
  congr 1
  omega

variable (M : Setup s t D tab)

theorem reduces (p : Onto t h) (hg : M.Good P Y) (hz : Holds Y Z p.val)
    (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs)
    (hd : DualColumns P gs) (hc : Encodes Z zs) {xs : Fin (h*n) → ℕ}
    (hx : Projects m (constant e h n ps rs gs zs) xs) :
    score (model M.T p) P = 2^(m - Module.finrank F (Submodule.span F
      (Set.range fun j : Fin d × Fin e => project (codec hp h) xs m
        (shear (model M.T p) j.1 j.2)))) := by
  obtain ⟨hfix,Q,hq,hS,hB⟩ := hg
  have ha : (model M.T p).Admits (model M.T p) (P,Q,Z) := by
    refine ⟨hq,fun v => ?_,fun x v => ?_⟩
    · change Z (p.val (M.T.S v)) = p.val (M.T.S (Q v))
      rw [hz,hS]
    · change Z (p.val (M.T.B x v)) = p.val (M.T.B (P x) (Q v))
      rw [hz,hB]
  let g : (model M.T p).stabilizer := ⟨(P,Q,Z),ha⟩
  have hf := fixed_of_fixer (p := p.val) (model M.T p) (s := s) rfl M.T.full
    (fun _ => rfl) (fun _ _ => rfl) M.u M.over g hfix
  exact eliminate _ g hf hp hr hd hc hx

#print axioms reduces

end Gruppen2048.Binary.Third.Small.Inter
