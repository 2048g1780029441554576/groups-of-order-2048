module

public import Gruppen2048.QuarticFlatMove
public import Gruppen2048.QuarticFlatUniversal

/-! Retain the induced basis change on the top space in the equivalence of scalar cocycles. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third

variable {d e : ℕ} {x y z : Code d e} {g h : BasisChange d}

def Over (x y : Code d e) (g : BasisChange d) : Prop :=
  ∃ (P : x.a.Q ≃* y.a.Q) (f : x.a.Q → F), Base.Above P g ∧
    (∀ v, y.a.c (P v) = x.a.c v) ∧ f 1 = 0 ∧
    ∀ v w, x.a.c v = 0 → x.a.c w = 0 →
      x.j v w + f (v*w) = f v + f w + y.j (P v) (P w)

theorem same_iff : Same x y ↔ ∃ g, Over x y g := by
  constructor
  · rintro ⟨P,f,h⟩
    obtain ⟨g,hg⟩ := Base.at_top P
    exact ⟨g,P,f,hg,h⟩
  · rintro ⟨_,P,f,_,h⟩
    exact ⟨P,f,h⟩

theorem Over.refl (x : Code d e) : x.Over x 1 :=
  ⟨MulEquiv.refl _,0,fun _ => rfl,fun _ => rfl,rfl,fun v w _ _ => by simp⟩

theorem Over.symm (h : x.Over y g) : y.Over x g⁻¹ := by
  obtain ⟨P,f,hg,hp,h1,h⟩ := h
  have hc (v) : x.a.c (P.symm v) = y.a.c v := by rw [← hp,P.apply_symm_apply]
  refine ⟨P.symm,fun v => -f (P.symm v),?_,hc,by simp [h1],?_⟩
  · intro v
    obtain ⟨w,rfl⟩ := P.surjective v
    rw [P.symm_apply_apply,hg]
    exact (g.symm_apply_apply _).symm
  · intro v w hv hw
    have he := h _ _ ((hc v).trans hv) ((hc w).trans hw)
    rw [P.apply_symm_apply,P.apply_symm_apply] at he
    dsimp only
    rw [map_mul]
    linear_combination -he

theorem Over.trans (u : x.Over y g) (v : y.Over z h) : x.Over z (h*g) := by
  obtain ⟨P,f,hg,hp,h1,hf⟩ := u
  obtain ⟨Q,k,hh,hq,k1,hk⟩ := v
  refine ⟨P.trans Q,fun w => f w + k (P w),fun w => ?_,fun w => ?_,by simp [h1,k1],?_⟩
  · rw [MulEquiv.trans_apply,hh,hg]; rfl
  · rw [MulEquiv.trans_apply,hq,hp]
  · intro w t hw ht
    dsimp only
    rw [map_mul,MulEquiv.trans_apply,MulEquiv.trans_apply]
    linear_combination hf w t hw ht + hk (P w) (P t) ((hp w).trans hw) ((hp t).trans ht)

theorem transport (x : Code d e) (g : BasisChange d) : ∃ y, x.Over y g := by
  obtain ⟨b,P,hg,hp⟩ := x.a.change g
  let k := fun v w => x.j (P.symm v) (P.symm w)
  have hc (v) : x.a.c (P.symm v) = b.c v := by rw [← hp,P.apply_symm_apply]
  have hl : b.Law k := by
    refine ⟨fun v hv => ?_,fun v hv => ?_,fun v w u hv hw hu => ?_⟩
    · simp only [k,map_one]; exact x.law.1 _ ((hc v).trans hv)
    · simp only [k,map_one]; exact x.law.2.1 _ ((hc v).trans hv)
    · simp only [k,map_mul]
      exact x.law.2.2 _ _ _ ((hc v).trans hv) ((hc w).trans hw) ((hc u).trans hu)
  have hn : b.Strong k := by
    obtain ⟨v,hv,w,hw,h⟩ := x.strong
    rw [Base.Strong,← series_iso P 1]
    exact ⟨P v,Subgroup.mem_map_of_mem P.toMonoidHom hv,P w,
      Subgroup.mem_map_of_mem P.toMonoidHom hw,by simpa only [k,P.symm_apply_apply] using h⟩
  refine ⟨⟨b,k,hl,hn⟩,P,0,hg,hp,rfl,fun v w _ _ => ?_⟩
  change x.j v w + 0 = 0 + 0 + k (P v) (P w)
  simp [k]

end Gruppen2048.Binary.Fourth.Flat.Code
