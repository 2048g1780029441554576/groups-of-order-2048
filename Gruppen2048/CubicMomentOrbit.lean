module

public import Gruppen2048.CubicMomentRecursion

/-! Die Gesamtzahl der Lösungen als Summe über Ränge der Quadratabbildung
und Bilder der Wirkung. Pro Paar bleibt ein lineares System für die Zeilen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

open Gruppen2048.Binary.Third.Interval

variable {d e f h : ℕ}

abbrev Mats (e h : ℕ) := Vec e →ₗ[F] Vec h

instance mats_finite (e h : ℕ) : Finite (Mats e h) := Module.finite_of_finite F
instance action_finite (d e h : ℕ) : Finite (ActionData d e h) := Module.finite_of_finite F

/-- Anzahl der Zeilentupel zu einem festen Paar (S,B). -/
noncomputable def rowCount (S : Mats e h) (B : ActionData d e h) : ℕ :=
  Nat.card {c : Rows d e // Sat c (S,B)}

theorem sat_diag (c : Rows d e) (p : Pairs d e h) :
    Sat c p ↔ ∀ x y, p.1 (pol (diag c) x y) +
      (p.2 x (pol (diag c) x y) + p.2 y (diag c x)) = 0 := by
  simp only [Sat,pol_diag]

/-- Ein Basiswechsel der ersten Schicht ändert die Anzahl nicht. -/
theorem rowCount_first (S : Mats e h) (B : ActionData d e h) (P : First d) :
    rowCount S (B.comp P.toLinearMap) = rowCount S B := by
  refine (Nat.card_congr ((changeColumnsEquiv P.symm (1 : First e)).toEquiv.subtypeEquiv
    fun c => ?_)).symm
  change _ ↔ Sat (changeColumns P.symm 1 c) _
  have hd (x : Vec d) : diag (changeColumns P.symm 1 c) x = diag c (P x) := by
    have hh := changeColumns_diag P.symm (1 : First e) c (P x)
    rwa [P.symm_apply_apply] at hh
  have hp (x y : Vec d) : pol (diag (changeColumns P.symm 1 c)) x y = pol (diag c) (P x) (P y) := by
    simp only [pol,hd,map_add]
  simp only [sat_diag,hd,hp]
  constructor
  · intro hc x y
    exact hc (P x) (P y)
  · intro hc x y
    have hh := hc (P.symm x) (P.symm y)
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,P.apply_symm_apply] at hh
    exact hh

/-- Beidseitige Multiplikation mit Basiswechseln. -/
def twoSided (Z : First h) (C : First e) : Mats e h ≃ₗ[F] Mats e h where
  toFun S := Z.toLinearMap.comp (S.comp C.toLinearMap)
  invFun S := Z.symm.toLinearMap.comp (S.comp C.symm.toLinearMap)
  map_add' S T := by rw [LinearMap.add_comp,LinearMap.comp_add]
  map_smul' c S := by rw [LinearMap.smul_comp,LinearMap.comp_smul,RingHom.id_apply]
  left_inv S := by
    refine LinearMap.ext fun w => ?_
    change Z.symm (Z (S (C (C.symm w)))) = S w
    rw [Z.symm_apply_apply,C.apply_symm_apply]
  right_inv S := by
    refine LinearMap.ext fun w => ?_
    change Z (Z.symm (S (C.symm (C w)))) = S w
    rw [Z.apply_symm_apply,C.symm_apply_apply]

theorem rowCount_two (S : Mats e h) (B : ActionData d e h) (Z : First h) (C : First e) :
    rowCount (twoSided Z C S) ((twoSided Z C).toLinearMap.comp B) = rowCount S B := by
  have a : Rows d e ≃ Rows d e := {
    toFun := fun c p => C (c p)
    invFun := fun c p => C.symm (c p)
    left_inv := fun c => funext fun p => C.symm_apply_apply _
    right_inv := fun c => funext fun p => C.apply_symm_apply _ }
  refine Nat.card_congr (({
    toFun := fun c p => C (c p)
    invFun := fun c p => C.symm (c p)
    left_inv := fun c => funext fun p => C.symm_apply_apply _
    right_inv := fun c => funext fun p => C.apply_symm_apply _ } :
      Rows d e ≃ Rows d e).subtypeEquiv fun c => ?_)
  change _ ↔ Sat (fun p => C.toLinearMap (c p)) (S,B)
  refine forall_congr' fun x => forall_congr' fun y => ?_
  simp only [diag,bil_map,← map_add C.toLinearMap]
  change Z (S (C _)) + (Z (B x (C _)) + Z (B y (C _))) = 0 ↔ _
  rw [← map_add,← map_add,Z.map_eq_zero_iff]
  rfl

/-- Summe über alle Wirkungen bei fester Quadratabbildung. -/
noncomputable def actionSum (d : ℕ) (S : Mats e h) : ℕ :=
  ∑ᶠ B : ActionData d e h, rowCount S B

theorem total_actions (d e h : ℕ) : total d e h = ∑ᶠ S : Mats e h, actionSum d S := by
  classical
  let : Fintype (Mats e h) := Fintype.ofFinite _
  let : Fintype (ActionData d e h) := Fintype.ofFinite _
  have a : {z : Rows d e × Pairs d e h // Sat z.1 z.2} ≃
      Σ p : Mats e h × ActionData d e h, {c : Rows d e // Sat c p} := {
    toFun := fun z => ⟨z.val.2,z.val.1,z.property⟩
    invFun := fun z => ⟨(z.2.val,z.1),z.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [total,Nat.card_congr a,Nat.card_sigma,Fintype.sum_prod_type,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [actionSum,finsum_eq_sum_of_fintype]
  rfl

theorem actionSum_two (S : Mats e h) (Z : First h) (C : First e) :
    actionSum d (twoSided Z C S) = actionSum d S := by
  classical
  let : Fintype (ActionData d e h) := Fintype.ofFinite _
  rw [actionSum,actionSum,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  let a : ActionData d e h ≃ ActionData d e h := {
    toFun := fun B => (twoSided Z C).toLinearMap.comp B
    invFun := fun B => (twoSided Z C).symm.toLinearMap.comp B
    left_inv := fun B => LinearMap.ext fun x => (twoSided Z C).symm_apply_apply _
    right_inv := fun B => LinearMap.ext fun x => (twoSided Z C).apply_symm_apply _ }
  rw [← Equiv.sum_comp a]
  exact Finset.sum_congr rfl fun B _ => rowCount_two S B Z C

/-- Unterräume gleicher Dimension gehen durch einen Basiswechsel ineinander über. -/
theorem spaces_move {n : ℕ} (U W : Submodule F (Vec n))
    (he : Module.finrank F U = Module.finrank F W) :
    ∃ Z : First n, U.map Z.toLinearMap = W := by
  obtain ⟨K,hK⟩ := Submodule.exists_isCompl U
  obtain ⟨L,hL⟩ := Submodule.exists_isCompl W
  have h1 := Submodule.finrank_add_eq_of_isCompl hK
  have h2 := Submodule.finrank_add_eq_of_isCompl hL
  let a : U ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ he
  let b : K ≃ₗ[F] L := LinearEquiv.ofFinrankEq _ _ (by omega)
  let Z : First n := (Submodule.prodEquivOfIsCompl U K hK).symm.trans
    ((LinearEquiv.prodCongr a b).trans (Submodule.prodEquivOfIsCompl W L hL))
  have hz (u : U) : Z u.val = (a u).val := by
    change Submodule.prodEquivOfIsCompl W L hL
      ((LinearEquiv.prodCongr a b) ((Submodule.prodEquivOfIsCompl U K hK).symm u.val)) = _
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    simp
  refine ⟨Z,le_antisymm ?_ ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (hz ⟨u,hu⟩).symm ▸ (a ⟨u,hu⟩).property
  · intro w hw
    refine ⟨(a.symm ⟨w,hw⟩).val,(a.symm ⟨w,hw⟩).property,?_⟩
    refine (hz _).trans ?_
    rw [a.apply_symm_apply]

/-- Matrizen gleichen Ranges sind beidseitig äquivalent. -/
theorem rank_move (S T : Mats e h)
    (he : Module.finrank F (LinearMap.range S) = Module.finrank F (LinearMap.range T)) :
    ∃ Z C, twoSided Z C S = T := by
  obtain ⟨Z,hZ⟩ := spaces_move _ _ he
  obtain ⟨C,hC⟩ := reframe (Z.toLinearMap.comp S) T (by rw [LinearMap.range_comp,hZ])
  exact ⟨Z,C,LinearMap.ext hC⟩

/-- Anzahl der Matrizen vom Rang r. -/
def rankCount (e h r : ℕ) : ℕ := frames h r / frames r r * frames e r

theorem rank_card (e h r : ℕ) (hr : r ≤ h) :
    Nat.card {S : Mats e h // Module.finrank F (LinearMap.range S) = r} = rankCount e h r := by
  classical
  let I := {W : Submodule F (Vec h) // Module.finrank F W = r}
  let : Fintype I := Fintype.ofFinite _
  rw [card_total_fibers (fun S : {S : Mats e h // Module.finrank F (LinearMap.range S) = r} =>
    (⟨LinearMap.range S.val,S.property⟩ : I))]
  have hf (W : I) : Nat.card {S : {S : Mats e h // Module.finrank F (LinearMap.range S) = r} //
      (⟨LinearMap.range S.val,S.property⟩ : I) = W} = frames e r := by
    have hh := range_card e W.val
    rw [W.property] at hh
    rw [← hh]
    exact Nat.card_congr {
      toFun := fun S => ⟨S.val.val,congrArg Subtype.val S.property⟩
      invFun := fun S => ⟨⟨S.val,by rw [S.property]; exact W.property⟩,Subtype.ext S.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hi : Nat.card I = frames h r / frames r r := by
    have hh := planes_id (V := Vec h) r (hr.trans_eq (finrank_vec_frames h).symm)
    rw [finrank_vec_frames] at hh
    rw [← hh]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun E => ⟨fun h => ⟨stable_id E,h⟩,fun h => h.2⟩)
  simp only [hf,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [← Nat.card_eq_fintype_card,hi,rankCount]

/-- Die Gesamtzahl als Summe über die Ränge der Quadratabbildung. -/
theorem total_ranks (d e h : ℕ) (T : ℕ → Mats e h)
    (hT : ∀ r ≤ h, r ≤ e → Module.finrank F (LinearMap.range (T r)) = r) :
    total d e h = ∑ r ∈ Finset.range (h+1), rankCount e h r * actionSum d (T r) := by
  classical
  let : Fintype (Mats e h) := Fintype.ofFinite _
  have hle (S : Mats e h) : Module.finrank F (LinearMap.range S) ≤ h :=
    (Submodule.finrank_le _).trans_eq (finrank_vec_frames h)
  rw [total_actions,finsum_eq_sum_of_fintype,← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (h+1)) (g := fun S : Mats e h => Module.finrank F (LinearMap.range S))
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle S)))]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [Finset.sum_congr rfl (g := fun _ => actionSum d (T r)) (fun S hS => by
    have hs := (Finset.mem_filter.mp hS).2
    have hre : r ≤ e := by
      rw [← hs]
      exact (LinearMap.finrank_range_le S).trans_eq (finrank_vec_frames e)
    obtain ⟨Z,C,rfl⟩ := rank_move (T r) S ((hT r hr' hre).trans hs.symm)
    exact actionSum_two _ _ _),Finset.sum_const,smul_eq_mul,← rank_card e h r hr',
    Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Die Summe über die Wirkungen als Summe über deren Bilder. -/
theorem actionSum_spaces (S : Mats e h) (B : Submodule F (Mats e h) → ActionData d e h)
    (hB : ∀ W : Submodule F (Mats e h), Module.finrank F W ≤ d → LinearMap.range (B W) = W) :
    actionSum d S = ∑ᶠ W : Submodule F (Mats e h),
      frames d (Module.finrank F W) * rowCount S (B W) := by
  classical
  let : Fintype (ActionData d e h) := Fintype.ofFinite _
  let : Fintype (Submodule F (Mats e h)) := Fintype.ofFinite _
  rw [actionSum,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise Finset.univ (fun X : ActionData d e h => LinearMap.range X)]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => rowCount S (B W)) (fun X hX => by
    have hx := (Finset.mem_filter.mp hX).2
    have hd : Module.finrank F W ≤ d := by
      rw [← hx]
      exact (LinearMap.finrank_range_le X).trans_eq (finrank_vec_frames d)
    obtain ⟨A,hA⟩ := reframe (B W) X ((hB W hd).trans hx.symm)
    have he : X = (B W).comp A.toLinearMap := (LinearMap.ext hA).symm
    rw [he,rowCount_first]),Finset.sum_const,smul_eq_mul,← range_card d W,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

end Gruppen2048.Binary.Third.Moment
