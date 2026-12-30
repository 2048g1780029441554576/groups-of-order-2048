module

public import Gruppen2048.CubicSmallSlices

/-! Eliminate both the middle rows and the scalar difference before taking
copies in the last layer. The last-layer action is the identity. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Shift

open Pairing Wide

variable {d n e h m : ℕ} {ps : Places} {s : Family d e} {rs gs : List ℕ}
    {P : First d}

def space (P : First d) (s : Family d e) :=
  LinearMap.range (difference P (1 : First 1)) ⊔ middleSpace s

def extra (n : ℕ) (ps : Places) (gs rs : List ℕ) :=
  deltaWords n (coeffWords ps gs) ++ rs

theorem span (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs) (hg : DualColumns P gs) :
    Submodule.span F (vectors (coeffCodec hp) (extra n ps gs rs)) = space P s := by
  have he : changeCoeffs P 1 = difference P 1 + LinearMap.id :=
    LinearMap.ext fun a => (changed_plus P 1 a).symm
  rw [extra,vectors_append,Submodule.span_union,deltaWords_span (coeffWords_ok hp hg),
    he,add_sub_cancel_right,space,rows_middle hp hr]

theorem quotient_ok (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs) (hg : DualColumns P gs)
    (xs : Fin n → ℕ) (hd : n = boundedRank n (extra n ps gs rs) + m)
    (hk : ∀ r ∈ extra n ps gs rs, applyBits (List.ofFn xs) r = 0)
    (hx : boundedRank m (List.ofFn xs) = m) :
    Function.Surjective (quotient hp xs m) ∧ LinearMap.ker (quotient hp xs m) = space P s := by
  have hm : space P s ≤ LinearMap.ker (quotient hp xs m) := by
    rw [← span hp hr hg,Submodule.span_le]
    rintro c ⟨r,h,hc⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,quotient_apply hp xs c r hc,hk r h,unpack_zero]
  have hq : Module.finrank F (LinearMap.range (quotient hp xs m)) = m := by
    rw [quotient,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,combine_rank,hx]
  have hh := (quotient hp xs m).finrank_range_add_finrank_ker
  rw [hq,(coeffCodec hp).finrank_eq,Interval.finrank_vec_frames] at hh
  refine ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (hq.trans (Interval.finrank_vec_frames m).symm)),(Submodule.eq_of_le_of_finrank_eq hm ?_).symm⟩
  rw [← span hp hr hg,← vectors_rank (coeffCodec hp)]
  exact (Nat.add_left_cancel (hh.trans (hd.trans (add_comm _ _)))).symm

theorem expand (a : Forms d h) : a = ∑ j : Fin h, tensor (unit j) (slice j a) := by
  funext p k
  rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single k]
  · simp [tensor,slice,unit,toField]
  · intro j _ hj
    simp [tensor,unit,hj]
  · simp

theorem slice_shift (a : Forms d h) (j : Fin h) :
    slice j (difference P 1 a) = difference P 1 (slice j a) := by
  have he (v : Vec h) (c : Coeffs d) :
      slice j (difference P 1 (tensor v c)) = difference P 1 (slice j (tensor v c)) := by
    change slice j (tensor v c - changeColumns P 1 (tensor v c)) = _
    rw [change_tensor,map_sub,slice_tensor,slice_tensor,map_smul,show (1 : First h) v = v from rfl,← smul_sub]
    rfl
  rw [expand a,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => he _ _

variable (A : Datum d e h) (π : Coeffs d →ₗ[F] Vec m) (hπ : LinearMap.ker π = space P A.s)

include hπ in
theorem kernel : LinearMap.ker (project π h) ≤ Wide.system A P 1 := by
  intro a ha
  have hh (j : Fin h) : ∃ c u, difference P 1 c + middleMap A.s u = slice j a := by
    have hu : slice j a ∈ space P A.s := by
      rw [← hπ,LinearMap.mem_ker]
      funext p
      rw [← project_apply,LinearMap.mem_ker.mp ha]
      rfl
    obtain ⟨_,⟨c,rfl⟩,_,⟨u,rfl⟩,he⟩ := Submodule.mem_sup.mp hu
    exact ⟨c,u,he⟩
  choose c u he using hh
  let b : Forms d h := fun p j => c j p 0
  let V := LinearMap.pi fun j => toField.comp (u j)
  have hc (j : Fin h) : slice j b = c j := by
    funext p i
    exact congrArg (c j p) (Subsingleton.elim _ _)
  have ha' : difference P 1 b + (fun p => V (coeff A.s p)) = a := by
    funext p j
    have hs := he j
    rw [← hc j,← slice_shift] at hs
    exact congrArg (fun x : Coeffs d => x p 0) hs
  refine Submodule.mem_sup.mpr ⟨_,⟨b,rfl⟩,_,⟨(V,0),?_⟩,ha'⟩
  apply diag_injective
  funext x
  rw [diag_motionMap]
  simp only [motion,LinearMap.zero_apply,map_zero,add_zero,diag,bil,quad,cross,map_sum,map_smul]

include hπ in
theorem mapped : (Wide.system A P 1).map (project π h) = Submodule.span F
    (Set.range fun p : Fin d × Fin e => project π h (shear A p.1 p.2)) := by
  have hd : (LinearMap.range (difference P (1 : First h))).map (project π h) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    rw [Submodule.mem_bot]
    funext i
    obtain ⟨⟨j,p⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hu : π (difference P 1 (slice j a)) = 0 := by
      rw [← LinearMap.mem_ker,hπ]
      exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
    rw [project_apply,slice_shift,hu]
    rfl
  rw [Wide.system,Submodule.map_sup,hd,bot_sup_eq,movement_span,Submodule.map_span,
    Set.image_union,Submodule.span_union,← Set.range_comp,← Set.range_comp]
  have hz : Submodule.span F (Set.range (project π h ∘
      (fun p : Fin e × Fin h => middleRow A p.1 p.2))) = ⊥ := by
    apply eq_bot_iff.mpr
    rw [Submodule.span_le]
    rintro _ ⟨⟨k,j⟩,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_bot]
    funext i
    obtain ⟨⟨a,p⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hu : π (middleMap A.s (middleMatchRow k)) = 0 := by
      rw [← LinearMap.mem_ker,hπ]
      exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
    rw [Function.comp_apply,project_apply,middleRow,slice_tensor,map_smul,hu,smul_zero]
    rfl
  rw [hz,bot_sup_eq]
  rfl

include hπ in
theorem fixed (hs : Function.Surjective π) (g : A.stabilizer)
    (hp : g.val.1 = P) (hz : g.val.2.2 = 1) (hf : ∃ x : A.space, g • x = x) :
    score A P = 2^(h*m - Module.finrank F (Submodule.span F
      (Set.range fun p : Fin d × Fin e => project π h (shear A p.1 p.2)))) := by
  have he := (Wide.score_eq A g).trans (term_fixed A g hf)
  rw [hp,hz] at he
  rw [he,← mapped A π hπ]
  have hh := Pairing.comap_dim (project π h) ((Wide.system A P 1).map (project π h))
  rw [Submodule.comap_map_eq,sup_eq_left.mpr (kernel A π hπ),
    LinearMap.range_eq_top.mpr (project_surj π hs h),sup_top_eq,finrank_top,
    Interval.finrank_vec_frames] at hh
  congr 1
  omega

#print axioms quotient_ok
#print axioms fixed

end Gruppen2048.Binary.Third.Small.Shift
