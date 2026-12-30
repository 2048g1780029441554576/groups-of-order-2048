module

public import Gruppen2048.CubicWideStrata
public import Gruppen2048.CubicWideFormula

/-! Forgetting redundant middle rows induces a surjection on middle
coordinates. It preserves the squares and the action, and it intertwines
the middle basis changes belonging to the same exterior changes. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r h : ℕ}

structure Restriction (A : Datum d r h) (D : Datum d e h) where
  L : Vec e →ₗ[F] Vec r
  onto : Function.Surjective L
  coeff_eq : ∀ p, L (coeff D.s p) = coeff A.s p
  square_eq : ∀ w, D.S w = A.S (L w)
  action_eq : ∀ x w, D.B x w = A.B x (L w)

namespace Restriction

variable {A : Datum d r h} {D : Datum d e h}

theorem exists_of (ht : (forget A).t = (forget D).t)
    (hi : middleSpace A.s ≤ middleSpace D.s) : Nonempty (Restriction A D) := by
  have hex (i : Fin r) : ∃ U, middleMap D.s U = middleMap A.s (middleMatchRow i) :=
    hi (LinearMap.mem_range_self _ _)
  choose U hU using hex
  let L : Vec e →ₗ[F] Vec r := LinearMap.pi fun i => (LinearMap.proj 0).comp (U i)
  have hc (p : Pair d) : L (coeff D.s p) = coeff A.s p := by
    funext i
    exact congrFun (congrFun (hU i) p) 0
  have hq (x : Vec d) : L (quad D.s x) = quad A.s x := by
    simp only [quad,cross,map_sum,map_smul,hc]
  have hs : Function.Surjective L := by
    have hh : AddSubgroup.closure (Set.range (quad A.s)) ≤ L.toAddMonoidHom.range := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨_,hq x⟩
    rw [quad_span] at hh
    exact fun w => hh (AddSubgroup.mem_top w)
  have ha : D.S = A.S.comp L := by
    refine middleMatch_ext D.s _ _ fun x => funext fun j => ?_
    rw [LinearMap.comp_apply,hq]
    exact congrArg (fun t : LastDual h →ₗ[F] TensorFn d => (t (LinearMap.proj j) x).2) ht.symm
  have hb (y : Vec d) : D.B y = (A.B y).comp L := by
    refine middleMatch_ext D.s _ _ fun x => funext fun j => ?_
    rw [LinearMap.comp_apply,hq]
    exact congrArg (fun t : LastDual h →ₗ[F] TensorFn d => (t (LinearMap.proj j) x).1 y) ht.symm
  exact ⟨⟨L,hs,hc,LinearMap.congr_fun ha,fun x => LinearMap.congr_fun (hb x)⟩⟩

theorem of_expand (a : Root d r h) (E : Over a.val.E e) :
    Nonempty (Restriction a.val.rep (expand a E).rep) := by
  apply exists_of
  · rw [Base.forget_rep,Base.forget_rep]
    rfl
  · change (forget a.val.rep).E ≤ (forget (expand a E).rep).E
    rw [Base.forget_rep,Base.forget_rep]
    exact E.property.1

variable (R : Restriction A D)

theorem cross_eq (x y : Vec d) : R.L (cross D.s x y) = cross A.s x y := by
  simp only [cross,map_sum,map_smul,R.coeff_eq]

theorem quad_eq (x : Vec d) : R.L (quad D.s x) = quad A.s x := R.cross_eq x x

theorem section_exists : ∃ J : Vec r →ₗ[F] Vec e, ∀ w, R.L (J w) = w := by
  obtain ⟨J,hJ⟩ := R.L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr R.onto)
  exact ⟨J,LinearMap.congr_fun hJ⟩

variable {P : First d} {Q : First e} {T : First r} {Z : First h}

theorem intertwines (ha : A.Admits A (P,T,Z)) (hd : D.Admits D (P,Q,Z)) (v : Vec e) :
    R.L (Q v) = T (R.L v) := by
  have he : R.L.comp Q.toLinearMap = T.toLinearMap.comp R.L := by
    refine middleMatch_ext D.s _ _ fun x => ?_
    change R.L (Q (quad D.s x)) = T (R.L (quad D.s x))
    rw [show Q (quad D.s x) = quad D.s (P x) from hd.quad_eq x,R.quad_eq,R.quad_eq]
    exact (ha.quad_eq x).symm
  exact LinearMap.congr_fun he v

theorem lift_shift (ha : A.Admits A (P,T,Z)) (hd : D.Admits D (P,Q,Z))
    (l : Vec d → Vec r)
    (hl : ∀ x y, T (cross A.s x y) + l (x+y) = l x + l y + cross A.s (P x) (P y)) :
    ∃ m : Vec d → Vec e, m 0 = 0 ∧ (∀ x, R.L (m x) = l x) ∧
      ∀ x y, Q (cross D.s x y) + m (x+y) = m x + m y + cross D.s (P x) (P y) := by
  obtain ⟨u,h0,hu⟩ := cross_change D.s D.s P Q hd.quad_eq
  have hc (x y : Vec d) : l (x+y) - R.L (u (x+y)) =
      (l x - R.L (u x)) + (l y - R.L (u y)) := by
    have he := congrArg R.L (hu x y)
    rw [map_add,R.intertwines ha hd,R.cross_eq,map_add,map_add,R.cross_eq] at he
    have hh := congrArg₂ (· - ·) (hl x y) he
    rw [add_sub_add_left_eq_sub,add_sub_add_right_eq_sub] at hh
    rw [hh]
    abel
  obtain ⟨B,hB⟩ := Layers.linear_of_additive (fun x => l x - R.L (u x)) hc
  obtain ⟨J,hJ⟩ := R.section_exists
  refine ⟨fun x => u x + J (B x),by simp [h0],fun x => ?_,fun x y => ?_⟩
  · rw [map_add,hJ,hB]
    abel
  · dsimp only
    rw [← add_assoc,hu,map_add B,map_add J]
    abel

#print axioms of_expand
#print axioms lift_shift

end Restriction
end Gruppen2048.Binary.Third.Wide
