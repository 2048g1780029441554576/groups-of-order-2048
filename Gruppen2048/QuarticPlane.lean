module

public import Gruppen2048.QuarticLayers

/-! When the middle dimension is two, a nonzero alternating form has zero
radical. The character and a surjection then determine the entire quadratic
map, without a list of quadratic quotients. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third

theorem plane_vectors : ∀ a b x : Vec 2, a ≠ 0 → b ≠ 0 → a ≠ b →
    x = 0 ∨ x = a ∨ x = b ∨ x = a+b := by
  intro a b x
  simp only [ne_eq,funext_iff,Fin.forall_fin_two,Pi.add_apply,Pi.zero_apply]
  generalize a 0 = a₀, a 1 = a₁, b 0 = b₀, b 1 = b₁, x 0 = x₀, x 1 = x₁
  rcases scalar_cases a₀ with rfl | rfl <;>
  rcases scalar_cases a₁ with rfl | rfl <;>
  rcases scalar_cases b₀ with rfl | rfl <;>
  rcases scalar_cases b₁ with rfl | rfl <;>
  rcases scalar_cases x₀ with rfl | rfl <;>
  rcases scalar_cases x₁ with rfl | rfl <;>
  decide +kernel

theorem plane_injective (D : ActionData 2 2 1) (ha : ∀ x, D x x = 0) (hn : D ≠ 0) :
    Function.Injective D := by
  obtain ⟨a,b,h⟩ : ∃ a b, D a b ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext fun a => LinearMap.ext (h a))
  have ha0 : a ≠ 0 := by rintro rfl; simp at h
  have hb0 : b ≠ 0 := by rintro rfl; simp at h
  have hab : a ≠ b := by rintro rfl; exact h (ha _)
  have hba : D b a ≠ 0 := by
    intro hz
    have hu := ha (a+b)
    simp only [map_add,LinearMap.add_apply,ha,hz,zero_add,add_zero] at hu
    exact h hu
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have he := LinearMap.mem_ker.mp hx
  change x = 0
  rcases plane_vectors a b x ha0 hb0 hab with h0 | rfl | rfl | rfl
  · exact h0
  · exact absurd (LinearMap.congr_fun he b) h
  · exact absurd (LinearMap.congr_fun he a) hba
  · have hh := LinearMap.congr_fun he b
    rw [map_add,LinearMap.add_apply,ha,add_zero,LinearMap.zero_apply] at hh
    exact absurd hh h

variable {d : ℕ} {A : Datum d 2 1} (r : Next A 1)

theorem Next.flat_plane (ht : r.T = 0) :
    ∃! p : Vec d →ₗ[F] Vec 2, Function.Surjective p ∧
      (∀ v, A.B v = r.D (p v)) ∧ ∀ v, quad A.s v = r.character v • p v := by
  have hi := plane_injective r.D r.laws.alt (r.flat_nonzero ht)
  obtain ⟨p,hp,hq⟩ := r.flat_factor ht
  have hq' (v : Vec d) : quad A.s v = r.character v • p v := by
    have h := hq v
    rw [LinearMap.ker_eq_bot.mpr hi,Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  have hs : Function.Surjective p := by
    have hle : AddSubgroup.closure (Set.range (quad A.s)) ≤ (LinearMap.range p).toAddSubgroup := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨v,rfl⟩
      rw [hq']
      exact (LinearMap.range p).smul_mem _ (LinearMap.mem_range_self p v)
    rw [quad_span] at hle
    exact fun w => hle (AddSubgroup.mem_top w)
  refine ⟨p,⟨hs,hp,hq'⟩,?_⟩
  rintro p' ⟨_,hp',_⟩
  exact LinearMap.ext fun v => hi ((hp' v).symm.trans (hp v))

theorem Next.flat_middle (ht : r.T = 0) :
    ∃ p : Vec d →ₗ[F] Vec 2, Function.Surjective p ∧
      middleSpace A.s = Set.range (fun l : Covec 2 => productCol r.character (l.comp p)) := by
  obtain ⟨p,⟨hs,_,hq⟩,_⟩ := r.flat_plane ht
  have he (f : Vec 2 →ₗ[F] Vec 1) :
      middleMap A.s f = productCol r.character ((toField.comp f).comp p) := by
    apply diag_injective
    funext x
    rw [middle_diag,hq,map_smul,diag_productCol,LinearMap.comp_apply,LinearMap.comp_apply]
    apply toField_inj
    rw [toField_from,map_smul,smul_eq_mul]
  refine ⟨p,hs,?_⟩
  ext a
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨toField.comp f,(he f).symm⟩
  · rintro ⟨l,rfl⟩
    refine ⟨fromField.comp l,?_⟩
    rw [he,show toField.comp (fromField.comp l) = l from LinearMap.ext fun _ => rfl]

end Gruppen2048.Binary.Fourth
