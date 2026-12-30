module

public import Gruppen2048.CubicPlaneValid
public import Gruppen2048.CubicPlanePureSpan
public import Gruppen2048.CubicPlaneMixedSpan
public import Gruppen2048.CubicPlaneChanges

/-! Die Bedingungen an die Parameter garantieren genau den Rang zwei. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

theorem plane_finrank {M : Type*} [AddCommGroup M] [Module F M]
    (u v : M) (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) :
    Module.finrank F (Submodule.span F ({u,v} : Set M)) = 2 := by
  let U := Submodule.span F ({u} : Set M)
  let V := Submodule.span F ({v} : Set M)
  have he : U ⊓ V = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro z hz
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hz.1
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hz.2
    rw [Submodule.mem_bot]
    rcases scalar_cases a with rfl | rfl
    · exact ha.symm.trans (zero_smul _ _)
    rcases scalar_cases b with rfl | rfl
    · exact hb.symm.trans (zero_smul _ _)
    rw [one_smul] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  have hf := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [he,finrank_bot,add_zero,show Module.finrank F U = 1 from finrank_span_singleton hu,
    show Module.finrank F V = 1 from finrank_span_singleton hv] at hf
  rw [Submodule.span_insert]
  exact hf

theorem pureTensor_rank (l g b : Covec d) (hl : l ≠ 0) (hg : g ≠ 0)
    (hne : l ≠ g) (hb : b ≠ 0) : Module.finrank F (tensorRows (pureTensor l g b)) = 2 := by
  rw [tensor_rows_finrank _ (pureTensor_inside l g b),pureTensor_span l g b hl hg hne hb]
  exact plane_finrank _ _ (fun h => hl (congrArg Prod.fst h))
    (fun h => hg (congrArg Prod.fst h)) (fun h => hne (congrArg Prod.fst h))

theorem mixedTensor_rank (l g a b : Covec d) (hne : l ≠ g)
    (ha : a ≠ 0) (hal : a ≠ l) (hb : b ≠ 0) (hbg : b ≠ g) :
    Module.finrank F (tensorRows (mixedTensor l g a b)) = 2 := by
  rw [tensor_rows_finrank _ (mixedTensor_inside l g a b),mixedTensor_span l g a b hne ha hal hb hbg]
  exact plane_finrank _ _ (fun h => one_ne_zero (show (1 : F) = 0 from congrArg Prod.snd h))
    (fun h => one_ne_zero (show (1 : F) = 0 from congrArg Prod.snd h))
    (fun h => hne (congrArg Prod.fst h))

theorem plane_not_single (t : TensorFn d) (h : Module.finrank F (tensorSpan t) = 2)
    (v : Target d) (hv : v ≠ 0) (hh : ∀ x, ∃ c : F, t x = c • v) : False := by
  have he : tensorSpan t ≤ Submodule.span F ({v} : Set (Target d)) := by
    rw [tensorSpan,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,hc⟩ := hh x
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have hr := Submodule.finrank_mono he
  rw [h,finrank_span_singleton hv] at hr
  contradiction

theorem lineTensor_null (l a : Covec d) (h : a = 0 ∨ a = l) : lineTensor l a = 0 := by
  funext x
  rcases h with rfl | rfl
  · simp [lineTensor]
  rcases scalar_cases (a x) with h | h <;> simp [lineTensor,h,mixed_twice]

theorem mixed_parameters (l g a b : Covec d)
    (h : Module.finrank F (tensorSpan (mixedTensor l g a b)) = 2) :
    a ≠ 0 ∧ a ≠ l := by
  have hn : ¬ (a = 0 ∨ a = l) := by
    intro he
    rw [mixedTensor,lineTensor_null l a he,zero_add] at h
    exact plane_not_single _ h (g,1)
      (fun hh => one_ne_zero (show (1 : F) = 0 from congrArg Prod.snd hh))
      (fun x => ⟨b x + g x * b x,rfl⟩)
  exact not_or.mp hn

theorem plane_complete (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤)
    (hr : Module.finrank F (tensorRows t) = 2) :
    (∃ l g a b : Covec d, l ≠ g ∧ a ≠ 0 ∧ a ≠ l ∧ b ≠ 0 ∧ b ≠ g ∧ t = mixedTensor l g a b) ∨
    (∃ l g b : Covec d, l ≠ 0 ∧ g ≠ 0 ∧ l ≠ g ∧ b ≠ 0 ∧ t = pureTensor l g b) := by
  rw [tensor_rows_finrank t hq] at hr
  rcases plane_basis (tensorSpan t) hr with ⟨l,g,hne,hs⟩ | ⟨l,g,z,w,hz,gz,hw,gw,hs⟩
  · obtain ⟨a,b,rfl⟩ := plane_mixed l g hne t ht hq hs.le
    obtain ⟨ha,hal⟩ := mixed_parameters l g a b hr
    rw [mixedTensor_swap] at hr
    obtain ⟨hb,hbg⟩ := mixed_parameters g l b a hr
    exact Or.inl ⟨l,g,a,b,hne,ha,hal,hb,hbg,rfl⟩
  · obtain ⟨b,rfl⟩ := plane_pure l g z w hz gz hw gw t ht hq hs.le
    have hl : l ≠ 0 := fun h => zero_ne_one ((LinearMap.congr_fun h z).symm.trans hz)
    have hg : g ≠ 0 := fun h => zero_ne_one ((LinearMap.congr_fun h w).symm.trans gw)
    have hn : l ≠ g := fun h => one_ne_zero (hz.symm.trans ((LinearMap.congr_fun h z).trans gz))
    have hb : b ≠ 0 := by
      rintro rfl
      refine plane_not_single _ hr (l,0) (fun h => hl (congrArg Prod.fst h)) (fun x => ⟨0,?_⟩)
      simp [pureTensor]
    exact Or.inr ⟨l,g,b,hl,hg,hn,hb,rfl⟩

end Gruppen2048.Binary.Third
