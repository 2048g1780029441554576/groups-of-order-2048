module

public import Gruppen2048.CubicWideOrigin
public import Gruppen2048.CubicWideTargets

/-! The two parents for [6,2,3], also occurring in [7,2,2], have
a common first factor and hence no affine obstruction. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d m e h : ℕ} {s : Family d e} {ps : Places} {rs : List ℕ}

theorem cross_unit (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs)
    (k : Fin e) (p : Fin m) (hk : rs[k.val]! = 2^p.val) (x y : Vec d) :
    cross s x y k = x (placesEquiv hp p).val.1 * y (placesEquiv hp p).val.2 := by
  rw [cross,Finset.sum_apply,← (placesEquiv hp).sum_comp]
  have hw (q : Fin m) : s.val k (placesEquiv hp q) = unit p q := by
    rw [← hr.2 k q,hk,deltaWords_unpack_pow]
  rw [Fintype.sum_eq_single p]
  · change _ * s.val k (placesEquiv hp p) = _
    rw [hw,unit,ite_eq_left rfl,mul_one]
  · intro q hq
    change _ * s.val k (placesEquiv hp q) = _
    rw [hw,unit,ite_eq_right (Ne.symm hq),mul_zero]

theorem shared_rows (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs)
    (i : Fin d) (j : Fin e → Fin d) (p : Fin e → Fin m) (hj : Function.Injective j)
    (hrp : ∀ k, rs[k.val]! = 2^(p k).val)
    (hps : ∀ k, ps[(p k).val]! = (i.val,(j k).val)) :
    Nonempty (Shared s) := by
  let w : Vec d →ₗ[F] Vec e := LinearMap.pi (fun k => coordForm (j k))
  refine ⟨⟨coordForm i,w,⟨unit i,?_⟩,?_,?_⟩⟩
  · exact ite_eq_left rfl
  · intro v
    exact ⟨Function.extend j v 0,funext (hj.extend_apply v 0)⟩
  · intro x y
    funext k
    have hh := (places_get hp (p k)).symm.trans (hps k)
    rw [cross_unit hp hr k (p k) (hrp k),Fin.ext (Prod.mk.inj hh).1,Fin.ext (Prod.mk.inj hh).2]
    rfl

theorem shared623 (j : Idx rows623) : Nonempty (Shared (family623 j)) := by
  obtain ⟨r,hr⟩ := j
  simp only [rows623,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · apply shared_rows places_good6 (family_rows _ _) 0
      (fun i : Fin 2 => ⟨i.val,by omega⟩) (fun i => ⟨i.val,by omega⟩)
    · exact fun _ _ he => Fin.ext (congrArg (fun z : Fin 6 => z.val) he)
    · dsimp only; decide +kernel
    · decide +kernel
  · apply shared_rows places_good6 (family_rows _ _) 0
      (fun i : Fin 2 => ⟨i.val+1,by omega⟩) (fun i => ⟨i.val+1,by omega⟩)
    · exact fun _ _ he => Fin.ext (Nat.succ.inj (congrArg Fin.val he))
    · dsimp only; decide +kernel
    · decide +kernel

theorem shared722 {s : Family 7 2} (hr : SolveRows places_good7 s rs)
    (hs : rs ∈ rows623) : Nonempty (Shared s) := by
  simp only [rows623,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · apply shared_rows places_good7 hr 0 (fun i => ⟨i.val,by omega⟩) (fun i => ⟨i.val,by omega⟩)
    · exact fun _ _ he => Fin.ext (congrArg (fun z : Fin 7 => z.val) he)
    · decide +kernel
    · decide +kernel
  · apply shared_rows places_good7 hr 0 (fun i => ⟨i.val+1,by omega⟩) (fun i => ⟨i.val+1,by omega⟩)
    · exact fun _ _ he => Fin.ext (Nat.succ.inj (congrArg Fin.val he))
    · decide +kernel
    · decide +kernel

theorem origin623 (j : Idx rows623) (U : Planes (family623 j) 3) :
    ∃ x : (datum U).space, ∀ g : (datum U).stabilizer, g • x = x :=
  Shared.common_fixed (A := datum U) (shared623 j).some (by decide)

#print axioms shared722
#print axioms origin623

end Gruppen2048.Binary.Third.Wide
