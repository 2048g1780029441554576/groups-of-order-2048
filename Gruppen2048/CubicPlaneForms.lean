module

public import Gruppen2048.CubicPlaneLin
public import Gruppen2048.CubicPlaneBasis
public import Gruppen2048.CubicPlaneMixed
public import Gruppen2048.CubicPlaneFactor
public import Gruppen2048.CubicPlanePure

/-! Die beiden Formen der Tensoren mit zweidimensionalem Träger. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

def pureTensor (l g b : Covec d) : TensorFn d :=
  fun x => ((g x * b x) • l + (l x * b x) • g, 0)

def mixedTensor (l g a b : Covec d) : TensorFn d :=
  lineTensor l a + lineTensor g b

theorem plane_quad (t : TensorFn d) (hq : tensorIn t ⊤)
    (u v : Target d) (f h : Vec d → F) (he : ∀ x, t x = f x • u + h x • v)
    (U : Target d →ₗ[F] F) (hu : U u = 1) (hv : U v = 0) : quadScalar f := by
  rw [plane_select u v t f h he U hu hv]
  exact quadScalar_image t hq U

theorem plane_mixed_first (l g : Covec d) (hl : l ≠ 0) (hne : l ≠ g)
    (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤)
    (f h : Vec d → F)
    (he : ∀ x, t x = f x • ((l,1) : Target d) + h x • ((g,1) : Target d)) :
    ∃ a b : Covec d, t = mixedTensor l g a b := by
  obtain ⟨z,hz,gz⟩ := planeBasis_separate l g hl hne
  have hv := mixed_vanish l g hne f h t ht (fun x => by rw [he x]; rfl)
    (fun x => by rw [he x]; simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_one])
  obtain ⟨a,ha⟩ := quadScalar_cut l hl f (plane_quad t hq _ _ f h he (planeEval z) hz gz)
    (fun x => (hv x).1)
  exact ⟨a,plane_complement l g f h t ht hq he a ha⟩

theorem plane_mixed (l g : Covec d) (hne : l ≠ g)
    (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤)
    (hs : tensorSpan t ≤ Submodule.span F ({(l,1),(g,1)} : Set (Target d))) :
    ∃ a b : Covec d, t = mixedTensor l g a b := by
  obtain ⟨f,h,he⟩ := plane_coords t _ _ hs
  by_cases hl : l = 0
  · have hg : g ≠ 0 := fun h0 => hne (hl.trans h0.symm)
    obtain ⟨b,a,hab⟩ := plane_mixed_first g l hg (Ne.symm hne) t ht hq h f
      (fun x => (he x).trans (add_comm _ _))
    exact ⟨a,b,hab.trans (add_comm _ _)⟩
  exact plane_mixed_first l g hl hne t ht hq f h he

theorem plane_pure (l g : Covec d) (z w : Vec d)
    (hz : l z = 1) (gz : g z = 0) (hw : l w = 0) (gw : g w = 1)
    (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤)
    (hs : tensorSpan t ≤ Submodule.span F ({(l,0),(g,0)} : Set (Target d))) :
    ∃ b : Covec d, t = pureTensor l g b := by
  obtain ⟨f,h,he⟩ := plane_coords t _ _ hs
  have hf (x : Vec d) : (t x).1 = (f x) • l + (h x) • g := by rw [he x]; rfl
  have h0 (x : Vec d) : (t x).2 = 0 := by
    rw [he x]
    simp only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero]
  have hv := pure_vanish l g z w hz gz hw gw f h t ht hf h0 (mixed_zero t ht)
  have hl : l ≠ 0 := fun heq => zero_ne_one ((LinearMap.congr_fun heq z).symm.trans hz)
  have hg : g ≠ 0 := fun heq => zero_ne_one ((LinearMap.congr_fun heq w).symm.trans gw)
  obtain ⟨b,hb⟩ := quadScalar_mul g hg f (plane_quad t hq _ _ f h he (planeEval z) hz gz)
    (fun x => (hv x).1)
  obtain ⟨c,hc⟩ := quadScalar_mul l hl h (plane_quad t hq ((g,0) : Target d) (l,0) h f
    (fun x => (he x).trans (add_comm _ _)) (planeEval w) gw hw) (fun x => (hv x).2)
  have heq := pure_equal l g z w hz gz hw gw b c t ht (fun x => by rw [hf,hb,hc]) h0
  subst c
  exact ⟨b,funext fun x => Prod.ext (by rw [hf,hb,hc]; rfl) (h0 x)⟩

end Gruppen2048.Binary.Third
