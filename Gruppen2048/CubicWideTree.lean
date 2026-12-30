module

public import Gruppen2048.CubicMomentMain

/-! A recursion over the image of the action. Each new column is free.
At every step, a two-sided change of coordinates can identify children. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment.Tree

open Gruppen2048.Binary.Third.Interval Pairing

variable {d e h n : ℕ}

open scoped Classical in
noncomputable def leaf (d : ℕ) (S : Mats e h) (W : Submodule F (Mats e h)) : ℕ :=
  if hw : ∃ X : ActionData d e h, LinearMap.range X = W then rowCount S hw.choose else 0

theorem leaf_range (S : Mats e h) (X : ActionData d e h) :
    leaf d S (LinearMap.range X) = rowCount S X := by
  have hw : ∃ Y : ActionData d e h, LinearMap.range Y = LinearMap.range X := ⟨X,rfl⟩
  rw [leaf,dite_eq_left hw]
  obtain ⟨P,hP⟩ := reframe X hw.choose hw.choose_spec.symm
  rw [show hw.choose = X.comp P.toLinearMap from (LinearMap.ext hP).symm,rowCount_first]

theorem leaf_move (S : Mats e h) (W : Submodule F (Mats e h)) (Z : First h) (C : First e)
    (hS : twoSided Z C S = S) :
    leaf d S (W.map (twoSided Z C).toLinearMap) = leaf d S W := by
  classical
  by_cases hw : ∃ X : ActionData d e h, LinearMap.range X = W
  · obtain ⟨X,rfl⟩ := hw
    rw [← LinearMap.range_comp,leaf_range,leaf_range]
    have hh := rowCount_two S X Z C
    rwa [hS] at hh
  · have hn : ¬∃ X : ActionData d e h,
        LinearMap.range X = W.map (twoSided Z C).toLinearMap := by
      rintro ⟨X,hX⟩
      apply hw
      refine ⟨(twoSided Z C).symm.toLinearMap.comp X,?_⟩
      rw [LinearMap.range_comp,hX,← Submodule.map_comp]
      simp
    rw [leaf,dite_eq_right hn,leaf,dite_eq_right hw]

noncomputable def grow (d : ℕ) (S : Mats e h) : ℕ → Submodule F (Mats e h) → ℕ
  | 0, W => leaf d S W
  | n+1, W => ∑ᶠ x : Mats e h, grow d S n (W ⊔ Submodule.span F {x})

theorem grow_move (S : Mats e h) (W : Submodule F (Mats e h)) (Z : First h) (C : First e)
    (hS : twoSided Z C S = S) :
    grow d S n (W.map (twoSided Z C).toLinearMap) = grow d S n W := by
  classical
  let : Fintype (Mats e h) := Fintype.ofFinite _
  induction n generalizing W with
  | zero => exact leaf_move S W Z C hS
  | succ n ih =>
    rw [grow,grow,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
    symm
    refine Fintype.sum_equiv (twoSided Z C).toEquiv _ _ fun x => ?_
    have he := ih (W ⊔ Submodule.span F {x})
    rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton] at he
    exact he.symm

theorem grow_columns (S : Mats e h) (W : Submodule F (Mats e h)) :
    grow d S n W =
      ∑ᶠ c : Fin n → Mats e h, leaf d S (W ⊔ Submodule.span F (Set.range c)) := by
  classical
  let : Fintype (Mats e h) := Fintype.ofFinite _
  induction n generalizing W with
  | zero =>
    rw [grow,finsum_eq_sum_of_fintype,Fintype.sum_unique,Set.range_eq_empty,
      Submodule.span_empty,sup_bot_eq]
  | succ n ih =>
    rw [grow,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Mats e h)).sum_comp
        (fun c => leaf d S (W ⊔ Submodule.span F (Set.range c))),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih,finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ = leaf d S (W ⊔ Submodule.span F (Set.range (Fin.cons x c)))
    rw [Fin.range_cons,← Set.singleton_union,Submodule.span_union,sup_assoc]

theorem lift_range {V : Type} [AddCommGroup V] [Module F V] (c : Fin d → V) :
    LinearMap.range (liftCombine c) = Submodule.span F (Set.range c) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ i, x i • c i) ∈ Submodule.span F (Set.range c)
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem (Submodule.span F (Set.range c)) (x i) (Submodule.subset_span ⟨i,rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1,liftCombine_single c i⟩

theorem actionSum_grow (d : ℕ) (S : Mats e h) : actionSum d S = grow d S d ⊥ := by
  classical
  let : Fintype (Mats e h) := Fintype.ofFinite _
  let : Fintype (ActionData d e h) := Fintype.ofFinite _
  let eqv : (Fin d → Mats e h) ≃ ActionData d e h :=
    ⟨liftCombine,unitColumns,unitColumns_lift,lift_unitColumns⟩
  rw [grow_columns,actionSum,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_equiv eqv _ _ fun c => ?_
  rw [bot_sup_eq,← lift_range,leaf_range]
  rfl

#print axioms actionSum_grow
#print axioms grow_move

end Gruppen2048.Binary.Third.Moment.Tree
