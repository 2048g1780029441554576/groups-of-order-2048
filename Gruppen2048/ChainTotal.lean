module

public import Gruppen2048.ChainWeigh

/-! # Die Zellsumme ist die Fixpunktzahl -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ} (P : First d)

/-- Feste Marken C, b, μ zusammen mit dem Schalter s. -/
structure Frame where
  C : Covec d
  b : Covec d
  u : Covec d
  s : F
  nz : b ≠ 0
  ne : b ≠ C
  hC : pullForm P C = C
  hu : pullForm P u = u
  hb : pullForm P b = b + s • C

theorem Frame.ext' {f g : Frame P} (h1 : f.C = g.C) (h2 : f.b = g.b) (h3 : f.u = g.u) (h4 : f.s = g.s) : f = g := by
  cases f; cases g
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4; rfl

instance covecFinite : Finite (Covec d) := Module.finite_of_finite F

instance : Finite (Frame P) := Finite.of_injective (fun f : Frame P => (f.C,f.b,f.u,f.s)) (by
  intro f g h
  simp only [Prod.mk.injEq] at h
  exact Frame.ext' P h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem fromField_toField (w : Vec 1) : fromField (toField w) = w := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

theorem first_one (A : First 1) : A = 1 := by
  refine LinearEquiv.ext fun w => ?_
  have h : ∀ w : Vec 1, w = 0 ∨ w = fromField 1 := by
    intro w
    rcases dich (toField w) with h | h
    · left; rw [← fromField_toField w,h,map_zero]
    · right; rw [← fromField_toField w,h]
  have hne : fromField 1 ≠ (0 : Vec 1) := fun h => one_ne_zero (congrFun h 0)
  rcases h w with rfl | rfl
  · rw [map_zero,map_zero]
  · rcases h (A (fromField 1)) with e | e
    · exact absurd (A.map_eq_zero_iff.mp e) hne
    · exact e

theorem single_good {C b u t : Covec d} {q : Coeffs d} : (single C b u t q).Good ↔
    b ≠ 0 ∧ b ≠ C ∧ (∃ o, lawMap d (fill (u,0) q + fill (t,0) (lineForm C b) + fill (C,1) o) = 0) ∧
      ¬ (q = 0 ∨ q = lineForm C b) := by
  constructor
  · rintro ⟨_,⟨o,ho⟩,hf⟩
    have hQ : ∀ (b' : Covec d), b' = b → lineForm C b' = 0 → False := by
      rintro _ rfl h
      have := hf 1 0 (fun v => by
        rw [single_Q,h,Third.diag_zero,map_zero]; simp)
      exact one_ne_zero this.1
    refine ⟨fun h => hQ b rfl (by rw [h]; exact lineMap_zero C),fun h => hQ b rfl (by rw [h]; exact lineMap_self C),
      ⟨o,(single_law C b u t q o).mp ho⟩,?_⟩
    have ht : (toField : Vec 1 →ₗ[F] F) ≠ 0 := fun h => one_ne_zero (LinearMap.congr_fun h (fromField 1))
    rintro (h | h)
    · refine ht (hf 0 toField fun v => ?_).2
      change 0 * _ + toField (diag q v) = 0
      rw [h,Third.diag_zero,map_zero,zero_mul,add_zero]
    · refine ht (hf 1 toField fun v => ?_).2
      change 1 * _ + toField (diag q v) = 0
      rw [single_Q,h,one_mul,CharTwo.add_self_eq_zero]
  · rintro ⟨h0,h1,⟨o,ho⟩,h2⟩
    refine ⟨⟨q,rfl⟩,⟨o,(single_law C b u t q o).mpr ho⟩,fun a U h => ?_⟩
    have hU : ∀ w : Vec 1, U w = toField w * U (fromField 1) := by
      intro w
      conv_lhs => rw [← fromField_toField w,show fromField (toField w) = toField w • fromField 1 by
        funext i; exact (mul_one (toField w)).symm]
      rw [map_smul,smul_eq_mul]
    have h3 : ∀ v, a * toField (diag (lineForm C b) v) + toField (diag q v) * U (fromField 1) = 0 := fun v => by
      rw [← hU,← single_Q C b u t q]; exact h v
    have h4 : U (fromField 1) = 0 := by
      refine (dich _).resolve_right fun e => h2 ?_
      rw [e] at h3
      rcases dich a with e' | e'
      · left
        refine Third.diag_injective (funext fun v => toField_inj ?_)
        have := h3 v
        rwa [e',zero_mul,zero_add,mul_one,← map_zero toField,← Third.diag_zero v] at this
      · right
        refine Third.diag_injective (funext fun v => toField_inj ?_)
        have := h3 v
        rw [e',one_mul,mul_one] at this
        exact (CharTwo.add_eq_zero.mp this).symm
    refine ⟨?_,LinearMap.ext fun w => by rw [hU,h4,mul_zero]; rfl⟩
    refine (dich a).resolve_right fun e => lineForm_ne_zero C b h0 h1 ?_
    refine Third.diag_injective (funext fun v => toField_inj ?_)
    have := h3 v
    rwa [e,h4,one_mul,mul_zero,add_zero,← map_zero toField,← Third.diag_zero v] at this

theorem single_fixed {C b u t : Covec d} {q : Coeffs d} (x s : F) :
    (P,(⟨1,fromField x,s⟩ : Turn 1)) • single C b u t q = single C b u t q ↔
      pullForm P C = C ∧ pullForm P b = b + s • C ∧ pullForm P u = u ∧
      t + pullForm P t + x • u = 0 ∧ q + changeCoeffs P 1 q + x • lineForm C b = 0 := by
  let g : First d × Turn 1 := (P,⟨1,fromField x,s⟩)
  let M := single C b u t q
  have e1 : ∀ v, (g • M).C v = C (P.symm v) := fun v => rfl
  have e2 : ∀ v, (g • M).b v = b (P.symm v) + s * C (P.symm v) := fun v => rfl
  have e3 : ∀ v, (g • M).tau v = t (P.symm v) + u (P.symm v) * x := fun v => rfl
  have e4 : ∀ v w, (g • M).mu v w = u (P.symm v) * toField w := fun v w => rfl
  have e5 : ∀ v, (g • M).q v = diag q (P.symm v) + M.Q (P.symm v) • fromField x := fun v => rfl
  have hx : ∀ v, toField (diag (x • lineForm C b) v) = x * M.Q v := by
    intro v
    rw [single_Q]
    simp only [diag,bil,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  constructor
  · intro h
    change g • M = M at h
    have hC : pullForm P C = C := LinearMap.ext fun v => by
      change C (P.symm v) = C v
      rw [← e1,h]; rfl
    have hu : pullForm P u = u := LinearMap.ext fun v => by
      have := e4 v (fromField 1)
      rw [h,single_mu] at this
      exact mul_right_cancel₀ one_ne_zero this.symm
    refine ⟨hC,LinearMap.ext fun v => ?_,hu,LinearMap.ext fun v => ?_,Third.diag_injective (funext fun v => toField_inj ?_)⟩
    · have h1 := e2 v
      have h2 : C (P.symm v) = C v := LinearMap.congr_fun hC v
      rw [h,h2] at h1
      change b (P.symm v) = b v + s * C v
      change b v = _ at h1
      linear_combination -h1 + (b (P.symm v)) * two_eq - (b (P.symm v)) * two_eq + (0:F) * two_eq + (-s * C v) * two_eq
    · have h1 := e3 v
      have h2 : u (P.symm v) = u v := LinearMap.congr_fun hu v
      rw [h,h2] at h1
      change t v = _ at h1
      change t v + t (P.symm v) + x * u v = 0
      linear_combination h1 + (t (P.symm v) + x * u v) * two_eq
    · have h1 := congrArg toField (e5 v)
      have h2 : M.Q (P.symm v) = M.Q v := by rw [← Mark.smul_Q M g v,h]
      rw [h,h2,map_add,map_smul,toField_from,smul_eq_mul] at h1
      change toField (diag q v) = _ at h1
      rw [Third.diag_add,Third.diag_add,Third.diag_zero,map_zero,map_add,map_add,hx,Mark.diag_change]
      linear_combination h1 + (toField (diag q (P.symm v)) + x * M.Q v) * two_eq
  · rintro ⟨hC,hb,hu,ht,hq⟩
    have hC' : ∀ v, C (P.symm v) = C v := LinearMap.congr_fun hC
    have hu' : ∀ v, u (P.symm v) = u v := LinearMap.congr_fun hu
    have hb' : ∀ v, b (P.symm v) = b v + s * C v := LinearMap.congr_fun hb
    change g • M = M
    refine Mark.ext (LinearMap.ext fun v => (e1 v).trans (hC' v)) (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_)
      (LinearMap.ext fun v => LinearMap.ext fun w => ?_) (funext fun v => toField_inj ?_)
    · rw [e2,hC',hb']
      change _ = b v
      linear_combination (s * C v) * two_eq
    · rw [e3,hu']
      have := LinearMap.congr_fun ht v
      change t v + t (P.symm v) + x * u v = 0 at this
      change _ = t v
      linear_combination this - t v * two_eq
    · rw [e4,hu']; rfl
    · have hQ : M.Q (P.symm v) = M.Q v := by
        change (b (P.symm v) + C (P.symm v)) * b (P.symm v) = (b v + C v) * b v
        rw [hC',hb']
        generalize b v = p; generalize C v = r
        clear * -
        revert p r s; decide
      have : toField (diag (q + changeCoeffs P 1 q + x • lineForm C b) v) = toField (diag 0 v) := by rw [hq]
      rw [Third.diag_add,Third.diag_add,Third.diag_zero,map_zero,map_add,map_add,hx,Mark.diag_change] at this
      rw [e5,hQ,map_add,map_smul,toField_from,smul_eq_mul]
      change _ = toField (diag q v)
      linear_combination this - toField (diag q v) * two_eq

/-- Der Beitrag als Summe über Rahmen und Lösungen. -/
theorem contribution_frames [Fintype (Frame P)] [∀ f : Frame P, Fintype (Proper P f.C f.b f.u)] :
    contribution 1 P = ∑ f : Frame P, ∑ z : Proper P f.C f.b f.u, heavy P f.C f.u z.1.1 := by
  classical
  let _ : Fintype (Turn 1) := Fintype.ofFinite _
  let _ : ∀ g : First d × Turn 1, Fintype (FixedMark g) := fun g => Fintype.ofFinite _
  rw [contribution,Nat.card_sigma]
  simp only [fixed_sum]
  rw [← Fintype.sum_sigma',← Fintype.sum_sigma']
  let f : (Σ f : Frame P, Proper P f.C f.b f.u) → Σ t : Turn 1, FixedMark (P,t) := fun z =>
    ⟨⟨1,fromField z.2.1.2.2,z.1.s⟩,single z.1.C z.1.b z.1.u z.2.1.2.1 z.2.1.1,by
      obtain ⟨F0,⟨⟨q,t,x⟩,h1,h2⟩⟩ := z
      obtain ⟨_,e1,e2,e3⟩ := (mem_sol P _ _ _ _ _ _ _).mp h1
      exact ⟨single_good.mpr ⟨F0.nz,F0.ne,e3,h2⟩,(single_fixed P x F0.s).mpr ⟨F0.hC,F0.hb,F0.hu,e2,e1⟩⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨F0,⟨⟨q,t,x⟩,h1⟩⟩ ⟨F1,⟨⟨q',t',x'⟩,h1'⟩⟩ h
      have a1 := congrArg Sigma.fst h
      have a2 : single F0.C F0.b F0.u t q = single F1.C F1.b F1.u t' q' :=
        congrArg (fun z : Σ t : Turn 1, FixedMark (P,t) => z.2.1) h
      have b1 : fromField x = fromField x' := congrArg Turn.x a1
      have b2 : F0.s = F1.s := congrArg Turn.s a1
      have b3 : x = x' := congrFun b1 0
      have b4 : F0.C = F1.C := congrArg Mark.C a2
      have b5 : F0.b = F1.b := congrArg Mark.b a2
      have b6 : t = t' := congrArg Mark.tau a2
      have b7 : F0.u = F1.u := LinearMap.ext fun v => by
        have := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Mark.mu a2) v) (fromField 1)
        exact mul_right_cancel₀ one_ne_zero this
      have b8 : q = q' := Third.diag_injective (congrArg Mark.q a2)
      obtain rfl := Frame.ext' P b4 b5 b7 b2
      subst b3 b6 b8; rfl
    · rintro ⟨⟨A,x,s⟩,M,hg,hm⟩
      obtain ⟨C,b,u,t,q,rfl⟩ := exists_single M hg.quad
      obtain rfl := first_one A
      obtain ⟨x,rfl⟩ : ∃ y, fromField y = x := ⟨toField x,fromField_toField x⟩
      obtain ⟨g1,g2,g3,g4⟩ := single_good.mp hg
      obtain ⟨k1,k2,k3,k4,k5⟩ := (single_fixed P x s).mp hm
      exact ⟨⟨⟨C,b,u,s,g1,g2,k1,k3,k2⟩,⟨(q,t,x),(mem_sol P _ _ _ _ _ _ _).mpr ⟨trivial,k5,k4,g3⟩,g4⟩⟩,rfl⟩
  refine (Fintype.sum_bijective f hf _ _ fun z => ?_).symm
  change 2 ^ _ = 2 ^ _
  rw [single_slack]

end Gruppen2048.Chain.Cell
