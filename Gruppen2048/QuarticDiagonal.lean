module

public import Gruppen2048.QuarticResidual

/-! A necessary and sufficient test for the top cochain equation. The only
unknown function in the test lives on the kernel of the cubic model. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {M : Type} [AddCommGroup M] {d e h k : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {u : L.Law B t}
    {c : Layers.Model u → Layers.Model u → Vec k} {a : M → Vec k}

theorem residual_of_exact {b : Layers.Model u → Vec k} (hb : ∀ x y, adjust c b x y = 0)
    (x y : Layers.Model u) :
    residual c (fun m => b (kernelElt u m)) x y =
      b (lift u x.val.1) + b (lift u y.val.1) - b (lift u (x.val.1 + y.val.1)) := by
  have he (v : Layers.Model u) :
      sectionChange c (fun m => b (kernelElt u m)) v = b v - b (lift u v.val.1) := by
    have hh := hb (kernelElt u v.val.2) (lift u v.val.1)
    rw [adjust,decompose,sub_sub,sub_eq_zero] at hh
    unfold sectionChange
    rw [show c (kernelElt u v.val.2) (lift u v.val.1) =
      _ from eq_sub_of_add_eq hh]
    abel
  have hh := hb x y
  rw [adjust,sub_sub,sub_eq_zero] at hh
  rw [residual,adjust,he,he,he,show (x*y).val.1 = x.val.1 + y.val.1 from rfl,
    show c x y = _ from eq_sub_of_add_eq hh]
  abel

theorem exact_iff_mixed (hc : Central c) :
    Exact c ↔ ∃ a : M → Vec k, Mixed c a ∧ ∀ x, reduced c a x x = 0 := by
  constructor
  · rintro ⟨b,hb⟩
    have h0 := hb 1 1
    rw [adjust,one_mul,hc.left,zero_add,sub_self,zero_sub,neg_eq_zero] at h0
    refine ⟨fun m => b (kernelElt u m),⟨h0,?_,?_⟩,?_⟩
    · intro m n
      rw [residual_of_exact hb]
      change b 1 + b 1 - b (lift u (0+0)) = 0
      rw [zero_add,h0,show lift u 0 = 1 from rfl,h0,zero_add,sub_self]
    · intro v m
      rw [residual_of_exact hb]
      change b (lift u v) + b 1 - b (lift u (v+0)) = 0
      rw [add_zero,h0,add_zero,sub_self]
    · intro v
      rw [reduced,residual_of_exact hb]
      change b (lift u v) + b (lift u v) - b (lift u (v+v)) = 0
      rw [twice,twice,show lift u 0 = 1 from rfl,h0,sub_self]
  · rintro ⟨a,hm,hd⟩
    have hr := residual_central hc hm.zero
    obtain ⟨l,_,hl⟩ := split_diagonal (reduced c a)
      (fun x => hr.left (lift u x)) (fun x => hr.right (lift u x)) (hm.reduced_assoc hc) hd
    refine ⟨fun x => sectionChange c a x + l x.val.1,fun x y => ?_⟩
    have he := hl x.val.1 y.val.1
    rw [reduced,← hm.factor hc x y] at he
    rw [adjust,show (x*y).val.1 = x.val.1 + y.val.1 from rfl]
    rw [show l (x.val.1 + y.val.1) = _ from eq_sub_of_add_eq' he,residual,adjust]
    abel

def errorColumns (c : Layers.Model u → Layers.Model u → Vec k) (a : M → Vec k) :=
  columns (fun x => reduced c a x x)

theorem Mixed.error_diag (hm : Mixed c a) (hc : Central c) (x : Vec d) :
    diag (errorColumns c a) x = reduced c a x x :=
  congrFun (pair_reconstruct _ (hm.reduced_assoc hc)
    (fun v => (residual_central hc hm.zero).left (lift u v))) x

theorem exact_iff_columns (hc : Central c) :
    Exact c ↔ ∃ a : M → Vec k, Mixed c a ∧ errorColumns c a = 0 := by
  rw [exact_iff_mixed hc]
  refine exists_congr fun a => and_congr_right fun hm => ?_
  have hz (x : Vec d) : diag (0 : Pair d → Vec k) x = 0 := by simp [diag,bil]
  constructor
  · intro hd
    exact diag_injective (funext fun x => (hm.error_diag hc x).trans ((hd x).trans (hz x).symm))
  · intro he x
    rw [← hm.error_diag hc x,he,hz]

variable {N : Type} [AddCommGroup N] {K : Layers N e h} {C : ActionData d e h}
    {r : Vec d → Vec d → N} {v : K.Law C r} {s s' : Family d e}
    {f : Layers.Model u → Layers.Model u → V k} {g : Layers.Model v → Layers.Model v → V k}

theorem iso_iff_columns [Finite M] [Finite N] (hu : Over u s) (hv : Over v s')
    (hB : Full L.square B) (hC : Full K.square C)
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (ht : FullTop f) (ht' : FullTop g) :
    Nonempty (Cover hf ≃* Cover hg) ↔
      ∃ (U : V k ≃* V k) (i : Layers.Model u ≃* Layers.Model v) (a : M → Vec k),
        let diff := fun x y => (U (f x y)).toAdd - (g (i x) (i y)).toAdd
        Mixed diff a ∧ errorColumns diff a = 0 := by
  rw [extension_iso_iff_cochain (kernel_eq hf hu hB ht) (kernel_eq hg hv hC ht')]
  refine exists_congr fun U => exists_congr fun i => ?_
  exact (exact_difference U i).symm.trans (exact_iff_columns (Central.difference hf hg U i))

end Gruppen2048.Binary.Fourth
