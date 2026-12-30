module

public import Gruppen2048.ChainManySum

/-! # Der Wert ist unter vertauschenden Wechseln unveränderlich -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k : ℕ} (P : First d) (A : First k)

/-- Feste Marken mit vorgegebenen linearen Anteilen. -/
abbrev Pinned (s : F) (C b : Covec d) (mu : Vec d →ₗ[F] Vec k →ₗ[F] F) :=
  {z : Vec k × Mark d k // (z.2.Good ∧ (P,(⟨A,z.1,s⟩ : Turn k)) • z.2 = z.2) ∧ z.2.C = C ∧ z.2.b = b ∧ z.2.mu = mu}

theorem pinned_sum (f : Root P) (u : Labels P A) [Fintype (Whole f u)] [Fintype (Pinned P A f.1.s f.1.C f.1.b (muX u.1).flip)] :
    ∑ z : Whole f u, load P u.1 f.1.C z.1.1 = ∑ z : Pinned P A f.1.s f.1.C f.1.b (muX u.1).flip, z.1.2.weight P := by
  let g : Whole f u → Pinned P A f.1.s f.1.C f.1.b (muX u.1).flip := fun z =>
    ⟨(z.1.2.2,mark f.1.C f.1.b u.1 z.1.2.1 z.1.1),
      ⟨(mark_good _ _ _ _ _).mpr ⟨line_nonzero.mpr ⟨f.1.nz,f.1.ne⟩,z.2.1.2.2,z.2.2⟩,
        (mark_fixed _ _ _ _ _ _ _ _ _).mpr ⟨f.1.hC,f.1.hb,u.2,z.2.1.2.1,z.2.1.1⟩⟩,rfl,rfl,rfl⟩
  refine Fintype.sum_bijective g ⟨?_,?_⟩ _ _ fun z => ?_
  · rintro ⟨⟨q,t,x⟩,h1⟩ ⟨⟨q',t',x'⟩,h1'⟩ h
    have a1 : x = x' := congrArg (fun z => z.1.1) h
    have a2 : mark f.1.C f.1.b u.1 t q = mark f.1.C f.1.b u.1 t' q' := congrArg (fun z => z.1.2) h
    have b6 : t = t' := congrArg Mark.tau a2
    have b8 : q = q' := funext fun j => Third.diag_injective (funext fun v => toField_inj (by
      exact congrFun (congrFun (congrArg Mark.q a2) v) j))
    subst a1 b6 b8; rfl
  · rintro ⟨⟨x,M⟩,⟨hg,hm⟩,h1,h2,h3⟩
    obtain ⟨C,b,u',t,q,rfl⟩ := exists_mark M hg.quad
    change C = f.1.C at h1
    change b = f.1.b at h2
    change (muX u').flip = (muX u.1).flip at h3
    have h4 : u' = u.1 := funext fun j => LinearMap.ext fun v => by
      have := LinearMap.congr_fun (LinearMap.congr_fun h3 v) (unit j)
      change muX u' (unit j) v = muX u.1 (unit j) v at this
      rwa [muX_unit,muX_unit] at this
    subst h1 h2 h4
    obtain ⟨g1,g2,g3⟩ := (mark_good _ _ _ _ _).mp hg
    obtain ⟨k1,k2,k3,k4,k5⟩ := (mark_fixed _ _ _ _ _ _ _ _ _).mp hm
    exact ⟨⟨(q,t,x),⟨k5,k4,g2⟩,g3⟩,rfl⟩
  · change 2 ^ _ = 2 ^ _
    rw [mark_slack]

variable {P A} {R : First d} {S : First k}

theorem weight_smul (hR : R * P = P * R) (M : Mark d k) : ((R,(⟨S,0,0⟩ : Turn k)) • M).weight P = M.weight P := by
  let g : First d × Turn k := (R,⟨S,0,0⟩)
  let e : Coeffs d ≃ₗ[F] Coeffs d := LinearEquiv.ofBijective (changeCoeffs R 1) (by
    have hi : Function.Injective (changeCoeffs R 1) := by
      intro a b h
      refine Third.diag_injective (funext fun v => ?_)
      have h1 := congrArg (fun c => diag c (R v)) h
      simp only [Mark.diag_change,LinearEquiv.symm_apply_apply] at h1
      exact h1
    exact ⟨hi,(changeCoeffs R 1).surjective_of_injective hi⟩)
  have he : ∀ c v, diag (e c) v = diag c (R.symm v) := fun c v => Mark.diag_change R c v
  have hc : ∀ c, e (changeCoeffs P 1 c) = changeCoeffs P 1 (e c) := by
    intro c
    refine Third.diag_injective (funext fun v => ?_)
    rw [he,Mark.diag_change,Mark.diag_change,he]
    have h1 : P.symm (R.symm v) = R.symm (P.symm v) := by
      have h2 := LinearEquiv.congr_fun hR (P.symm (R.symm v))
      change R (P (P.symm (R.symm v))) = P (R (P.symm (R.symm v))) at h2
      rw [P.apply_symm_apply,R.apply_symm_apply] at h2
      apply R.injective; apply P.injective
      rw [← h2,R.apply_symm_apply,P.apply_symm_apply]
    rw [h1]
  have h1 : (M.slack ⊔ LinearMap.range (changeCoeffs P 1 - LinearMap.id)).map e.toLinearMap =
      (g • M).slack ⊔ LinearMap.range (changeCoeffs P 1 - LinearMap.id) := by
    rw [Submodule.map_sup]
    congr 1
    · ext c
      constructor
      · rintro ⟨c,h,rfl⟩; exact (Mark.slack_smul (M := M) g c).mpr h
      · intro h
        refine ⟨e.symm c,(Mark.slack_smul (M := M) g _).mp ?_,e.apply_symm_apply c⟩
        have : changeCoeffs g.1 1 (e.symm c) = c := e.apply_symm_apply c
        rw [this]; exact h
    · ext c
      constructor
      · rintro ⟨_,⟨c,rfl⟩,rfl⟩
        refine ⟨e c,?_⟩
        change changeCoeffs P 1 (e c) - e c = e (changeCoeffs P 1 c - c)
        rw [map_sub,hc]
      · rintro ⟨c,rfl⟩
        refine ⟨_,⟨e.symm c,rfl⟩,?_⟩
        change e (changeCoeffs P 1 (e.symm c) - e.symm c) = changeCoeffs P 1 c - c
        rw [map_sub,hc,e.apply_symm_apply]
  unfold Mark.weight
  rw [← h1]
  congr 1
  exact (Submodule.Quotient.equiv _ _ e rfl).finrank_eq.symm

/-- Die Zeilen von μ nach dem Wechsel (R,S). -/
def shift (R : First d) (S : First k) (u : Fin k → Covec d) : Fin k → Covec d := fun j => pullForm R (muX u (S.symm (unit j)))

theorem muX_shift (u : Fin k → Covec d) (w : Vec k) (v : Vec d) : muX (shift R S u) w v = muX u (S.symm w) (R.symm v) := by
  have h : S.symm w = ∑ j, w j • S.symm (unit j) := by
    conv_lhs => rw [vec_sum w,map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [muX_apply,h,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

theorem pull_commute (hR : R * P = P * R) (l : Covec d) : pullForm P (pullForm R l) = pullForm R (pullForm P l) := by
  refine LinearMap.ext fun v => ?_
  change l (R.symm (P.symm v)) = l (P.symm (R.symm v))
  have h : (R * P).symm v = (P * R).symm v := by rw [hR]
  have h1 : (R * P).symm v = P.symm (R.symm v) := rfl
  have h2 : (P * R).symm v = R.symm (P.symm v) := rfl
  rw [← h1,h,h2]

def moveRoot (hR : R * P = P * R) (f : Root P) : Root P := ⟨{
  C := pullForm R f.1.C
  b := pullForm R f.1.b
  u := 0
  s := f.1.s
  nz := fun h => f.1.nz (LinearMap.ext fun v => by
    have h1 := LinearMap.congr_fun h (R v)
    change f.1.b (R.symm (R v)) = 0 at h1
    rwa [R.symm_apply_apply] at h1)
  ne := fun h => f.1.ne (LinearMap.ext fun v => by
    have h1 := LinearMap.congr_fun h (R v)
    change f.1.b (R.symm (R v)) = f.1.C (R.symm (R v)) at h1
    rwa [R.symm_apply_apply] at h1)
  hC := by rw [pull_commute hR,f.1.hC]
  hu := rfl
  hb := by rw [pull_commute hR,f.1.hb]; rfl },rfl⟩

theorem shift_fixed (hR : R * P = P * R) (hS : S * A = A * S) {u : Fin k → Covec d} (hu : MuFixed P A u) : MuFixed P A (shift R S u) := by
  rw [muFixed_iff] at hu ⊢
  intro v w
  rw [muX_shift,muX_shift,← hu (R.symm v) (S.symm w)]
  have h1 : (S * A).symm w = (A * S).symm w := by rw [hS]
  have h2 : (R * P).symm v = (P * R).symm v := by rw [hR]
  have h3 : A.symm (S.symm w) = S.symm (A.symm w) := h1
  have h4 : P.symm (R.symm v) = R.symm (P.symm v) := h2
  rw [h3,h4]

/-- Unveränderlichkeit des Wertes. -/
theorem worth_move (hR : R * P = P * R) (hS : S * A = A * S) {ls : List (List ℕ × ℤ)} (hs : Sieve A ls)
    (f : Root P) (u : Labels P A) :
    worth P A ls (pullForm R f.1.C) (pullForm R f.1.b) (shift R S u.1) = worth P A ls f.1.C f.1.b u.1 := by
  classical
  have := point_finite (d := d) (k := k)
  let f' := moveRoot hR f
  let u' : Labels P A := ⟨shift R S u.1,shift_fixed hR hS u.2⟩
  let _ : Fintype (Whole f u) := Fintype.ofFinite _
  let _ : Fintype (Whole f' u') := Fintype.ofFinite _
  let _ : Fintype (Pinned P A f.1.s f.1.C f.1.b (muX u.1).flip) := Fintype.ofFinite _
  let _ : Fintype (Pinned P A f'.1.s f'.1.C f'.1.b (muX u'.1).flip) := Fintype.ofFinite _
  have h1 := whole_sum hs f u
  have h2 := whole_sum hs f' u'
  rw [pinned_sum] at h1 h2
  refine h2.symm.trans (Eq.trans ?_ h1)
  congr 2
  let g : First d × Turn k := (R,⟨S,0,0⟩)
  have hfix : ∀ (x : Vec k) (M : Mark d k), (P,(⟨A,S x,f.1.s⟩ : Turn k)) • (g • M) = g • M ↔ (P,(⟨A,x,f.1.s⟩ : Turn k)) • M = M := by
    intro x M
    have h3 : ((P,(⟨A,S x,f.1.s⟩ : Turn k)) : First d × Turn k) * g = g * (P,(⟨A,x,f.1.s⟩ : Turn k)) := by
      refine Prod.ext hR.symm (Turn.ext hS.symm ?_ ?_)
      · change A 0 + S x = S x + 0
        rw [map_zero,zero_add,add_zero]
      · change f.1.s + 0 = 0 + f.1.s
        rw [zero_add,add_zero]
    rw [← mul_smul,h3,mul_smul]
    exact (MulAction.toPerm g).injective.eq_iff
  have hgood : ∀ M : Mark d k, (g • M).Good ↔ M.Good := fun M =>
    ⟨fun h => by have := Mark.good_smul g⁻¹ h; rwa [inv_smul_smul] at this,fun h => Mark.good_smul g h⟩
  have cancel : ∀ l l' : Covec d, pullForm R l = pullForm R l' ↔ l = l' := fun l l' =>
    ⟨fun h => LinearMap.ext fun v => by
      have h1 := LinearMap.congr_fun h (R v)
      change l (R.symm (R v)) = l' (R.symm (R v)) at h1
      rwa [R.symm_apply_apply] at h1,fun h => by rw [h]⟩
  have e1 : ∀ M : Mark d k, (g • M).C = pullForm R M.C := fun M => rfl
  have e2 : ∀ M : Mark d k, (g • M).b = pullForm R M.b := fun M => LinearMap.ext fun v => by
    rw [Mark.smul_b]; change _ + 0 * _ = _; rw [zero_mul,add_zero]; rfl
  have e3 : ∀ M : Mark d k, (g • M).mu = (muX u'.1).flip ↔ M.mu = (muX u.1).flip := by
    intro M
    have h5 : ∀ v w, (muX u'.1).flip v w = (muX u.1).flip (R.symm v) (S.symm w) := fun v w => muX_shift u.1 w v
    constructor
    · intro h
      refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
      have h6 := LinearMap.congr_fun (LinearMap.congr_fun h (R v)) (S w)
      rw [h5,Mark.smul_mu] at h6
      change M.mu (R.symm (R v)) (S.symm (S w)) = _ at h6
      rwa [R.symm_apply_apply,S.symm_apply_apply] at h6
    · intro h
      refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
      rw [h5,← h]; rfl
  let e : Pinned P A f.1.s f.1.C f.1.b (muX u.1).flip ≃ Pinned P A f'.1.s f'.1.C f'.1.b (muX u'.1).flip :=
    Equiv.subtypeEquiv (S.toEquiv.prodCongr (MulAction.toPerm g)) fun z => by
      change (z.2.Good ∧ _) ∧ _ ∧ _ ∧ _ ↔ ((g • z.2).Good ∧ (P,(⟨A,S z.1,f.1.s⟩ : Turn k)) • (g • z.2) = g • z.2) ∧
        (g • z.2).C = pullForm R f.1.C ∧ (g • z.2).b = pullForm R f.1.b ∧ (g • z.2).mu = _
      rw [hgood,hfix,e1,e2,e3,cancel,cancel]
  exact (Fintype.sum_equiv e _ _ fun z => (weight_smul (S := S) hR z.1.2).symm).symm

end Gruppen2048.Chain.Many
