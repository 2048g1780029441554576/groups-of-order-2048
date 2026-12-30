module

public import Gruppen2048.CubicMomentCount
public import Gruppen2048.CubicSolveMove
public import Gruppen2048.CubicMiddleAll

/-! Lösungen zu beliebigen, auch abhängigen Zeilen. Der Lösungsraum hängt
nur vom Zeilenraum ab, bis auf freie Werte in den überzähligen Richtungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

open Gruppen2048.Binary.Third.Interval

variable {d e f h : ℕ}

abbrev Rows (d e : ℕ) := Pair d → Vec e
abbrev Pairs (d e h : ℕ) := (Vec e →ₗ[F] Vec h) × ActionData d e h

/-- Die kubische Bedingung ohne Unabhängigkeit der Zeilen. -/
def Sat (c : Rows d e) (p : Pairs d e h) : Prop :=
  ∀ x y, p.1 (bil c x y + bil c y x) + (p.2 x (bil c x y + bil c y x) + p.2 y (diag c x)) = 0

theorem sat_family (s : Family d e) (p : Pairs d e h) :
    Sat (coeff s) p ↔ Compatible s p.1 p.2 := Iff.rfl

def solveGen (c : Rows d e) (h : ℕ) : Submodule F (Pairs d e h) where
  carrier := {p | Sat c p}
  zero_mem' := by
    intro x y
    simp
  add_mem' {p q} hp hq := by
    intro x y
    have hh := congrArg₂ (· + ·) (hp x y) (hq x y)
    simp only [add_zero] at hh
    rw [← hh]
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply]
    abel
  smul_mem' c p hp := by
    intro x y
    have hh := congrArg (c • ·) (hp x y)
    simp only [smul_zero] at hh
    rw [← hh]
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,smul_add]

instance pairs_finite (d e h : ℕ) : Finite (Pairs d e h) := by
  have : Finite (Vec e →ₗ[F] Vec h) := Module.finite_of_finite F
  have : Finite (ActionData d e h) := Module.finite_of_finite F
  infer_instance

theorem pairs_card (d e h : ℕ) : Nat.card (Pairs d e h) = 2^(e*h*(d+1)) := by
  have h1 : Module.finrank F (Vec e →ₗ[F] Vec h) = e*h := by
    rw [Module.finrank_linearMap]
    simp
  have h2 : Module.finrank F (ActionData d e h) = d*(e*h) := by
    rw [Module.finrank_linearMap,h1]
    simp
  rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K := F),
    Module.natCard_eq_pow_finrank (K := F) (V := ActionData d e h),h1,h2,Nat.card_zmod,← pow_add]
  congr 1
  ring

/-- Der Lösungsraum als additive Gruppe. -/
def solveSub (c : Rows d e) (h : ℕ) : AddSubgroup (Pairs d e h) where
  carrier := {p | Sat c p}
  zero_mem' := (solveGen c h).zero_mem
  add_mem' := (solveGen c h).add_mem
  neg_mem' {p} hp := by
    intro x y
    have hh := congrArg Neg.neg (hp x y)
    simp only [neg_zero] at hh
    rw [← hh]
    simp only [Prod.fst_neg,Prod.snd_neg,LinearMap.neg_apply,neg_add]

/-- Bei unabhängigen Zeilen ist die Lösungszahl eine Potenz der skalaren. -/
theorem solveGen_family (s : Family d e) (h : ℕ) :
    Nat.card (solveGen (coeff s) h) = 2^(h * Module.finrank F (solveSpace s)) := by
  have a : solveGen (coeff s) h ≃ (Module.Dual F (Vec h) →ₗ[F] solveSpace s) := {
    toFun := fun p => solveMap p.property
    invFun := fun g => ⟨(solveEquiv d e h).symm ((solveSpace s).subtype.comp g),by
      refine (compatible_iff_solve _ _ _).mpr fun l => ?_
      have hh := LinearMap.congr_fun
        ((solveEquiv d e h).apply_symm_apply ((solveSpace s).subtype.comp g)) l
      change solvePair _ _ l = _ at hh
      rw [hh]
      exact (g l).property⟩
    left_inv := fun _ => rfl
    right_inv := fun g => by
      refine LinearMap.ext fun l => Subtype.ext ?_
      exact LinearMap.congr_fun
        ((solveEquiv d e h).apply_symm_apply ((solveSpace s).subtype.comp g)) l }
  let b : solveSpace s ≃ₗ[F] Vec (Module.finrank F (solveSpace s)) :=
    LinearEquiv.ofFinrankEq _ _ (finrank_vec_frames _).symm
  have a' : (Module.Dual F (Vec h) →ₗ[F] solveSpace s) ≃
      (Module.Dual F (Vec h) →ₗ[F] Vec (Module.finrank F (solveSpace s))) := {
    toFun := fun g => b.toLinearMap.comp g
    invFun := fun g => b.symm.toLinearMap.comp g
    left_inv := fun g => LinearMap.ext fun l => b.symm_apply_apply _
    right_inv := fun g => LinearMap.ext fun l => b.apply_symm_apply _ }
  rw [Nat.card_congr (a.trans a'),Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,
    Module.finrank_linearMap,Subspace.dual_finrank_eq,finrank_vec_frames,finrank_vec_frames]

/-- Zeilen als lineare Abbildung der Funktionale. -/
def rowMap (c : Rows d e) : (Vec e →ₗ[F] Vec 1) →ₗ[F] Coeffs d where
  toFun U := fun p => U (c p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowSpace (c : Rows d e) : Submodule F (Coeffs d) := LinearMap.range (rowMap c)

theorem rowSpace_family (s : Family d e) : rowSpace (coeff s) = middleSpace s := rfl

/-- Beliebige Zeilen entstehen aus unabhängigen durch eine Einbettung. -/
theorem rows_factor (c : Rows d e) (s : Family d f) (hs : middleSpace s = rowSpace c) :
    ∃ J : Vec f →ₗ[F] Vec e, Function.Injective J ∧ ∀ p, c p = J (coeff s p) := by
  have hu (i : Fin e) : ∃ U : Vec f →ₗ[F] Vec 1,
      middleMap s U = rowMap c (LinearMap.pi fun _ => LinearMap.proj i) := by
    have hm : rowMap c (LinearMap.pi fun _ => LinearMap.proj i) ∈ middleSpace s :=
      hs ▸ LinearMap.mem_range_self _ _
    exact hm
  choose U hU using hu
  let J : Vec f →ₗ[F] Vec e := LinearMap.pi fun i => (LinearMap.proj 0).comp (U i)
  have hJ (p : Pair d) : c p = J (coeff s p) := by
    funext i
    exact (congrFun (congrFun (hU i) p) 0).symm
  refine ⟨J,(injective_iff_map_eq_zero J).mpr fun v hv => ?_,hJ⟩
  funext k
  obtain ⟨V,hV⟩ : middleMap s (LinearMap.pi fun _ => LinearMap.proj k) ∈ rowSpace c :=
    hs ▸ LinearMap.mem_range_self _ _
  have he : middleMap s (V.comp J) = middleMap s (LinearMap.pi fun _ => LinearMap.proj k) := by
    rw [← hV]
    funext p
    exact congrArg V (hJ p).symm
  have hh := congrFun (LinearMap.congr_fun (middle_injective s he) v) 0
  change V (J v) 0 = v k at hh
  rw [← hh,hv,map_zero]
  rfl

theorem bil_map (J : Vec f →ₗ[F] Vec e) (c : Rows d f) (x y : Vec d) :
    bil (fun p => J (c p)) x y = J (bil c x y) := by
  simp only [bil,map_sum,map_smul]

/-- Einschränkung der Paare längs einer Abbildung der mittleren Schicht. -/
def restrictPair (J : Vec f →ₗ[F] Vec e) (h : ℕ) : Pairs d e h →ₗ[F] Pairs d f h where
  toFun p := (p.1.comp J,
    { toFun := fun x => (p.2 x).comp J
      map_add' := fun x y => by rw [map_add,LinearMap.add_comp]
      map_smul' := fun c x => by rw [map_smul,LinearMap.smul_comp,RingHom.id_apply] })
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sat_map (J : Vec f →ₗ[F] Vec e) (c : Rows d f) (p : Pairs d e h) :
    Sat (fun r => J (c r)) p ↔ Sat c (restrictPair J h p) := by
  simp only [Sat,diag,bil_map,← map_add J]
  rfl

theorem restrictPair_onto {J : Vec f →ₗ[F] Vec e} (hJ : Function.Injective J) (h : ℕ) :
    Function.Surjective (restrictPair (d := d) J h) := by
  obtain ⟨K,hK⟩ := LinearMap.exists_leftInverse_of_injective J (LinearMap.ker_eq_bot.mpr hJ)
  intro p
  refine ⟨restrictPair K h p,Prod.ext ?_ ?_⟩
  · refine LinearMap.ext fun w => ?_
    exact congrArg p.1 (LinearMap.congr_fun hK w)
  · refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
    exact congrArg (p.2 x) (LinearMap.congr_fun hK w)

/-- Urbilder unter surjektiven Homomorphismen haben denselben Index. -/
theorem comap_card {A B : Type} [AddGroup A] [AddGroup B] [Finite A] [Finite B]
    (g : A → B) (ha : ∀ x y, g (x+y) = g x + g y) (hg : Function.Surjective g)
    (H : AddSubgroup B) :
    Nat.card {a // g a ∈ H} * Nat.card B = Nat.card H * Nat.card A := by
  let k : A →+ B := AddMonoidHom.mk' g ha
  have h1 := (H.comap k).card_mul_index
  have h2 := H.card_mul_index
  rw [AddSubgroup.index_comap_of_surjective H (f := k) hg] at h1
  change Nat.card {a // g a ∈ H} * _ = _ at h1
  rw [← h1,← h2]
  ring

/-- Lösungszahl bei beliebigen Zeilen. -/
theorem solveGen_card (c : Rows d e) (s : Family d f) (hs : middleSpace s = rowSpace c)
    (hf : f ≤ e) (h : ℕ) :
    Nat.card (solveGen c h) =
      2^(h*(e-f)*(d+1)) * 2^(h * Module.finrank F (solveSpace s)) := by
  obtain ⟨J,hJ,hc⟩ := rows_factor c s hs
  obtain rfl : c = fun p => J (coeff s p) := funext hc
  have hh := comap_card (A := Pairs d e h) (B := Pairs d f h) (restrictPair J h)
    (fun _ _ => rfl) (restrictPair_onto hJ h) (solveSub (coeff s) h)
  have he : Nat.card {p : Pairs d e h // restrictPair J h p ∈ solveSub (coeff s) h} =
      Nat.card (solveGen (fun p => J (coeff s p)) h) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p => (sat_map J (coeff s) p).symm)
  have ht : Nat.card (solveSub (coeff s) h) =
      2^(h * Module.finrank F (solveSpace s)) := solveGen_family s h
  rw [he,ht,pairs_card,pairs_card] at hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [Nat.add_sub_cancel_left]
  refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (f*h*(d+1))) ?_
  rw [hh,← pow_add,← pow_add,← pow_add]
  congr 1
  ring

/-- Vertreterfamilie zu einem Zeilenraum. -/
noncomputable def spaceFamily (E : Submodule F (Coeffs d)) : Family d (Module.finrank F E) :=
  (middle_all E rfl).choose

theorem spaceFamily_middle (E : Submodule F (Coeffs d)) : middleSpace (spaceFamily E) = E :=
  (middle_all E rfl).choose_spec

/-- Dimension des Lösungsraums T(E). -/
noncomputable def dimT (E : Submodule F (Coeffs d)) : ℕ :=
  Module.finrank F (solveSpace (spaceFamily E))

theorem dimT_middle (s : Family d e) :
    dimT (middleSpace s) = Module.finrank F (solveSpace s) := by
  have key (E : Submodule F (Coeffs d)) (k : ℕ) (t : Family d k) (hk : Module.finrank F E = k)
      (ht : middleSpace t = E) : dimT E = Module.finrank F (solveSpace t) := by
    subst hk
    exact solve_finrank_same ((spaceFamily_middle E).trans ht.symm)
  exact key _ _ s (middle_finrank s) rfl

theorem dimT_moved (P : First d) (E : Submodule F (Coeffs d)) :
    dimT (movedSpace P E) = dimT E := by
  obtain ⟨t,ht⟩ := middle_all (movedSpace P E) (movedSpace_dim P E)
  rw [← ht,dimT_middle]
  exact (solve_finrank_middle P (by rw [spaceFamily_middle]; exact ht.symm)).symm

theorem rowSpace_finrank_le (c : Rows d e) : Module.finrank F (rowSpace c) ≤ e := by
  have hh := LinearMap.finrank_range_le (rowMap c)
  rwa [Module.finrank_linearMap,finrank_vec_frames,finrank_vec_frames,mul_one] at hh

theorem solveGen_card_space (c : Rows d e) (h : ℕ) :
    Nat.card (solveGen c h) = 2^(h*(e-Module.finrank F (rowSpace c))*(d+1)) *
      2^(h * dimT (rowSpace c)) :=
  solveGen_card c (spaceFamily (rowSpace c)) (spaceFamily_middle _) (rowSpace_finrank_le c) h

end Gruppen2048.Binary.Third.Moment
