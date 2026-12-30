module

public import Gruppen2048.CubicLineKey

/-! Lineare Hilfsaussagen für Tensoren mit zweidimensionalem Träger. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

theorem tensorLaw_sub {t u : TensorFn d} (ht : tensorLaw t) (hu : tensorLaw u) :
    tensorLaw (t - u) := by
  intro x y
  have he : tensorPol (t - u) x y = tensorPol t x y - tensorPol u x y := by
    simp only [tensorPol,Pi.sub_apply]
    abel
  rw [he]
  simp only [Prod.snd_sub,Prod.fst_sub,Pi.sub_apply,LinearMap.sub_apply]
  calc
    _ = ((tensorPol t x y).2 + ((tensorPol t x y).1 x + (t x).1 y)) -
        ((tensorPol u x y).2 + ((tensorPol u x y).1 x + (u x).1 y)) := by abel
    _ = 0 := by rw [ht x y,hu x y,sub_zero]

theorem tensorIn_sub {t u : TensorFn d} (ht : tensorIn t ⊤) (hu : tensorIn u ⊤) :
    tensorIn (t - u) ⊤ := by
  intro U
  obtain ⟨a,_,ha⟩ := ht U
  obtain ⟨b,_,hb⟩ := hu U
  exact ⟨a-b,Submodule.mem_top,fun x => by rw [diag_sub,ha,hb,Pi.sub_apply,map_sub]⟩

def planeEval (z : Vec d) : Target d →ₗ[F] F :=
  (LinearMap.applyₗ z) ∘ₗ LinearMap.fst F (Covec d) F

theorem planeEval_apply (z : Vec d) (p : Target d) : planeEval z p = p.1 z := rfl

theorem plane_coords (t : TensorFn d) (u v : Target d)
    (hs : tensorSpan t ≤ Submodule.span F ({u,v} : Set (Target d))) :
    ∃ f h : Vec d → F, ∀ x, t x = f x • u + h x • v := by
  have he (x : Vec d) : ∃ a b : F, a • u + b • v = t x :=
    Submodule.mem_span_pair.mp (hs (Submodule.subset_span ⟨x,rfl⟩))
  choose f h hh using he
  exact ⟨f,h,fun x => (hh x).symm⟩

theorem plane_select (u v : Target d) (t : TensorFn d) (f h : Vec d → F)
    (he : ∀ x, t x = f x • u + h x • v)
    (U : Target d →ₗ[F] F) (hu : U u = 1) (hv : U v = 0) :
    f = fun x => U (t x) := by
  funext x
  simp only [he x,map_add,map_smul,hu,hv,smul_eq_mul,mul_one,mul_zero,add_zero]

theorem plane_complement (l g : Covec d) (f h : Vec d → F)
    (t : TensorFn d) (ht : tensorLaw t) (hq : tensorIn t ⊤)
    (hs : ∀ x, t x = f x • ((l,1) : Target d) + h x • ((g,1) : Target d))
    (a : Covec d) (ha : ∀ x, f x = a x + l x * a x) :
    ∃ b : Covec d, t = lineTensor l a + lineTensor g b := by
  have he (x : Vec d) : (t - lineTensor l a) x = h x • ((g,1) : Target d) := by
    rw [Pi.sub_apply,hs x,ha x,lineTensor,add_sub_cancel_left]
  obtain ⟨b,hb⟩ := tensorLaw_line g (t - lineTensor l a)
    (tensorLaw_sub ht (lineTensor_law _ _)) (tensorIn_sub hq (lineTensor_inside _ _))
    (fun x => by rw [he]; simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one])
  exact ⟨b, (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)⟩

end Gruppen2048.Binary.Third
