module

public import Gruppen2048.ChainTotal

/-! # Rahmen und Zellen -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ} (P : First d)

/-- Der Wert einer Zelle, ohne Koordinaten. -/
noncomputable def value (C b u : Covec d) : ℕ := 2 ^ Module.finrank F (Coeffs d ⧸ base P C u) *
  (Nat.card (sol P C b u ⊤) + Nat.card (sol P C b u (base P C u)) - 4)

theorem value_line {C b b' : Covec d} (u : Covec d) (h : lineForm C b = lineForm C b') : value P C b u = value P C b' u := by
  have hs : ∀ E, sol P C b u E = sol P C b' u E := by
    intro E
    ext ⟨q,t,x⟩
    rw [mem_sol,mem_sol,h]
  unfold value
  rw [hs,hs]

theorem line_shift (C b : Covec d) (e : F) : lineForm C (b + e • C) = lineForm C b := by
  change lineLinear C (b + e • C) = lineLinear C b
  have h : lineLinear C C = 0 := lineMap_self C
  rw [map_add,map_smul,h,smul_zero,add_zero]

theorem twice_covec (C : Covec d) : C + C = 0 := LinearMap.ext fun _ => CharTwo.add_self_eq_zero _

abbrev Fixed := {u : Covec d // pullForm P u = u}

open Classical in
/-- Der zum Schlüssel gehörige Schalter. -/
noncomputable def switch (a : LineKey P) (e : F) : F := if a.l = 0 then e else if pullForm P a.b = a.b then 0 else 1

theorem key_switch (a : LineKey P) (e : F) : pullForm P a.b = a.b + switch P a e • a.l := by
  unfold switch
  split_ifs with h1 h2
  · rw [h1,smul_zero,add_zero]
    rcases a.stable with h | h
    · exact h
    · rw [h,h1,add_zero]
  · rw [h2,zero_smul,add_zero]
  · rw [one_smul]; exact a.stable.resolve_left h2

theorem pull_add (a b : Covec d) : pullForm P (a+b) = pullForm P a + pullForm P b := rfl
theorem pull_smul (s : F) (b : Covec d) : pullForm P (s • b) = s • pullForm P b := rfl

noncomputable def toFrame (z : LineKey P × Fixed P × F) : Frame P where
  C := z.1.l
  b := z.1.b + z.2.2 • z.1.l
  u := z.2.1.1
  s := switch P z.1 z.2.2
  nz := by
    rcases dich z.2.2 with h | h <;> rw [h]
    · rw [zero_smul,add_zero]; exact z.1.nz
    · rw [one_smul]; intro h
      exact z.1.ne (LinearMap.ext fun v => CharTwo.add_eq_zero.mp (LinearMap.congr_fun h v))
  ne := by
    rcases dich z.2.2 with h | h <;> rw [h]
    · rw [zero_smul,add_zero]; exact z.1.ne
    · rw [one_smul]; intro h; exact z.1.nz (add_eq_right.mp h)
  hC := z.1.fixed
  hu := z.2.1.2
  hb := by
    rw [pull_add,pull_smul,z.1.fixed,key_switch P z.1 z.2.2]
    exact add_right_comm _ _ _

theorem key_ext {a c : LineKey P} (h1 : a.l = c.l) (h2 : a.b = c.b) : a = c := by
  cases a; cases c
  simp only at h1 h2
  subst h1 h2; rfl

theorem toFrame_bijective : Function.Bijective (toFrame P) := by
  constructor
  · rintro ⟨a,⟨u,hu⟩,e⟩ ⟨a',⟨u',hu'⟩,e'⟩ h
    have h1 : a.l = a'.l := congrArg Frame.C h
    have h2 : a.b + e • a.l = a'.b + e' • a'.l := congrArg Frame.b h
    have h3 : u = u' := congrArg Frame.u h
    have h4 : switch P a e = switch P a' e' := congrArg Frame.s h
    subst h3
    by_cases hC : a.l = 0
    · have hC' : a'.l = 0 := h1 ▸ hC
      rw [hC,hC',smul_zero,smul_zero,add_zero,add_zero] at h2
      rw [switch,switch,ite_eq_left hC,ite_eq_left hC'] at h4
      rw [key_ext P h1 h2,h4]
    · have he : e = e' := by
        by_contra hne
        have hsum : a'.b = a.b + a.l := by
          rcases dich e with r | r <;> rcases dich e' with r' | r'
          · exact absurd (r.trans r'.symm) hne
          · rw [r,r',zero_smul,add_zero,one_smul,← h1] at h2
            rw [h2,add_assoc,twice_covec,add_zero]
          · rw [r,r',zero_smul,add_zero,one_smul] at h2; exact h2.symm
          · exact absurd (r.trans r'.symm) hne
        have s1 := a.small
        have s2 := a'.small
        rw [← h1,hsum,add_assoc,twice_covec,add_zero] at s2
        have s3 : a.b = a.b + a.l := (covecEquiv d).injective (Fin.ext (by
          rw [covecEquiv_val,covecEquiv_val]; exact le_antisymm s1 s2))
        exact hC (left_eq_add.mp s3)
      subst he
      rw [← h1] at h2
      rw [key_ext P h1 (add_right_cancel h2)]
  · intro f
    by_cases hC : f.C = 0
    · have hb := f.hb
      rw [hC,smul_zero,add_zero] at hb
      refine ⟨(⟨f.C,f.b,f.nz,f.ne,by rw [hC,add_zero],f.hC,Or.inl hb⟩,⟨f.u,f.hu⟩,f.s),Frame.ext' P rfl ?_ rfl ?_⟩
      · change f.b + f.s • f.C = f.b
        rw [hC,smul_zero,add_zero]
      · change switch P _ _ = f.s
        rw [switch,ite_eq_left hC]
    · have hst : pullForm P f.b = f.b ∨ pullForm P f.b = f.b + f.C := by
        have h := f.hb
        rcases dich f.s with r | r <;> rw [r] at h
        · left; rwa [zero_smul,add_zero] at h
        · right; rwa [one_smul] at h
      have hsw : ∀ (a : LineKey P), a.l = f.C → (pullForm P a.b = a.b ↔ pullForm P f.b = f.b) → ∀ e, switch P a e = f.s := by
        intro a ha hi e
        rw [switch,ite_eq_right (ha ▸ hC)]
        have h := f.hb
        rcases dich f.s with r | r
        · rw [r,zero_smul,add_zero] at h
          rw [ite_eq_left (hi.mpr h),r]
        · rw [r,one_smul] at h
          rw [ite_eq_right (fun k => hC (left_eq_add.mp ((hi.mp k).symm.trans h))),r]
      by_cases hs : covecCode f.b ≤ covecCode (f.b+f.C)
      · refine ⟨(⟨f.C,f.b,f.nz,f.ne,hs,f.hC,hst⟩,⟨f.u,f.hu⟩,0),Frame.ext' P rfl ?_ rfl (hsw _ rfl Iff.rfl _)⟩
        change f.b + (0:F) • f.C = f.b
        rw [zero_smul,add_zero]
      · have hback : f.b + f.C + f.C = f.b := by rw [add_assoc,twice_covec,add_zero]
        refine ⟨(⟨f.C,f.b+f.C,fun h => f.ne (LinearMap.ext fun v => CharTwo.add_eq_zero.mp (LinearMap.congr_fun h v)),
          fun h => f.nz (add_eq_right.mp h),by rw [hback]; exact (not_le.mp hs).le,f.hC,?_⟩,⟨f.u,f.hu⟩,1),
          Frame.ext' P rfl ?_ rfl (hsw _ rfl ?_ _)⟩
        · rw [pull_add,f.hC]
          rcases hst with h | h <;> rw [h]
          · exact Or.inl rfl
          · exact Or.inr rfl
        · change f.b + f.C + (1:F) • f.C = f.b
          rw [one_smul,hback]
        · change pullForm P (f.b+f.C) = f.b+f.C ↔ _
          rw [pull_add,f.hC]
          exact add_left_inj _

/-- Der Beitrag einer Klasse als Summe über Schlüssel. -/
theorem contribution_keys [Fintype (LineKey P)] [Fintype (Fixed P)] :
    contribution 1 P = ∑ a : LineKey P, ∑ u : Fixed P, value P a.l a.b u.1 := by
  classical
  let _ : Fintype (Frame P) := Fintype.ofFinite _
  let _ : ∀ f : Frame P, Fintype (Proper P f.C f.b f.u) := fun f => Fintype.ofFinite _
  have h1 : 2 * contribution 1 P = ∑ f : Frame P, value P f.C f.b f.u := by
    rw [contribution_frames,Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => proper_sum P f.u f.nz f.ne f.hC f.hu f.hb
  have h2 : ∑ f : Frame P, value P f.C f.b f.u = ∑ z : LineKey P × Fixed P × F, value P z.1.l z.1.b z.2.1.1 :=
    (Fintype.sum_bijective (toFrame P) (toFrame_bijective P) _ _ fun z =>
      (value_line P _ (line_shift z.1.l z.1.b z.2.2)).symm).symm
  rw [h2,Fintype.sum_prod_type] at h1
  simp only [Fintype.sum_prod_type,Finset.sum_const,smul_eq_mul,Finset.card_univ,ZMod.card,← Finset.mul_sum] at h1
  omega

theorem fixed_list {gs : List ℕ} (hg : DualColumns P gs) [Fintype (Fixed P)] (w : ℕ → ℕ) :
    ((fixedCodes d gs).map w).sum = ∑ u : Fixed P, w (covecCode u.1) := by
  have aux : ((List.range (2^d)).map fun x => if applyBits gs x == x then w x else 0).sum =
      ∑ i : Fin (2^d), if applyBits gs i.val == i.val then w i.val else 0 :=
    ((Fin.sum_univ_eq_sum_range (fun x => if applyBits gs x == x then w x else 0) (2^d)).trans (sum_range_list _ _)).symm
  rw [fixedCodes,map_filter_sum,aux]
  symm
  refine Fintype.sum_of_injective (fun u : Fixed P => covecEquiv d u.1) (fun a b h => Subtype.ext ((covecEquiv d).injective h)) _ _ ?_ ?_
  · intro i hi
    refine ite_eq_right fun h => hi ⟨⟨(covecEquiv d).symm i,?_⟩,(covecEquiv d).apply_symm_apply i⟩
    apply (covecEquiv d).injective
    apply Fin.ext
    rw [covecEquiv_val,covecEquiv_val,← hg.apply,covecEquiv_symm_code]
    exact beq_iff_eq.mp h
  · intro u
    have : (applyBits gs (covecEquiv d u.1).val == (covecEquiv d u.1).val) = true := by
      rw [covecEquiv_val,hg.apply,u.2]; exact beq_self_eq_true _
    rw [ite_eq_left this,covecEquiv_val]

/-- Die ausführbare Summe ist der Beitrag der Klasse. -/
theorem contribution_total {ps : Places} {ts : List Test} {gs : List ℕ} (hp : GoodPlaces d m ps) (ht : Covers d ts)
    (hg : DualColumns P gs) : contribution 1 P = total d m ps ts gs := by
  classical
  let _ : Fintype (LineKey P) := Fintype.ofFinite _
  let _ : Fintype (Fixed P) := Fintype.ofFinite _
  rw [contribution_keys]
  unfold total
  dsimp only
  rw [pairs_sum]
  refine Fintype.sum_of_injective (pairKey P) (pairKey_inj P) _ _ ?_ ?_
  · intro u hu
    exact ite_eq_right (fun h => hu ((validPair_range hg.apply u).mp h))
  · intro a
    rw [ite_eq_left ((validPair_range hg.apply _).mpr ⟨a,rfl⟩),pairKey_fst_val,pairKey_snd_val,fixed_list P hg]
    exact Finset.sum_congr rfl fun u _ => (cell_value P a.l a.b u.1 hp ht hg).symm

end Gruppen2048.Chain.Cell
