module

public import Gruppen2048.QuarticFlatFlags

/-! Every distinguished linear functional gives a quadratic refinement with the required radical. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

theorem quotient_plane {r : Vec 3} (hr : r ≠ 0) :
    ∃ p : Vec 3 →ₗ[F] Vec 2, Function.Surjective p ∧ ∀ x, p x = 0 ↔ x = 0 ∨ x = r := by
  let S := Submodule.span F {r}
  have hh : Module.finrank F (Vec 3 ⧸ S) = Module.finrank F (Vec 2) := by
    have hu := S.finrank_quotient_add_finrank
    rw [show Module.finrank F S = 1 from finrank_span_singleton hr,
      Module.finrank_pi,Fintype.card_fin] at hu
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  let i := LinearEquiv.ofFinrankEq _ _ hh
  refine ⟨i.toLinearMap.comp S.mkQ,i.surjective.comp S.mkQ_surjective,fun x => ?_⟩
  change i (Submodule.Quotient.mk x) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff,Submodule.Quotient.mk_eq_zero,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    rcases scalar_cases c with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact ⟨0,zero_smul _ _⟩
  exact ⟨1,one_smul _ _⟩

theorem odd_form {r : Vec 3} (hr : r ≠ 0) (l : Covec 3) :
    ∃ c : Vec 3 → Vec 3 → F, Normal c ∧ (∃ x y, c x y ≠ c y x) ∧ (∀ x, c r x = c x r) ∧
      ∀ v, c v v = l v + odd r v := by
  obtain ⟨p,hp,he⟩ := quotient_plane hr
  let c := fun x y => l x * l y + p x 0 * p y 0 + p x 1 * p y 1 + p x 0 * p y 1
  have hh : Normal c := normal_bil
    (fun x y z => by simp only [c,map_add,Pi.add_apply,add_mul]; abel)
    (fun x y z => by simp only [c,map_add,Pi.add_apply,mul_add]; abel)
  refine ⟨c,hh,?_,fun x => ?_,fun v => ?_⟩
  · obtain ⟨x,hx⟩ := hp (unit 0)
    obtain ⟨y,hy⟩ := hp (unit 1)
    refine ⟨x,y,?_⟩
    simp [c,hx,hy,unit,mul_comm (l y) (l x)]
  · simp [c,(he r).mpr (Or.inr rfl),mul_comm]
  have h0 : p v = 0 ↔ p v 0 = 0 ∧ p v 1 = 0 := by
    constructor
    · intro h; simp [h]
    rintro ⟨h0,h1⟩
    funext i; fin_cases i <;> assumption
  have hv : odd r v = mask (p v 0) (p v 1) := by simp only [odd,mask,← h0,he]
  have hq : ∀ a i j : F, a*a + i*i + j*j + i*j = a + mask i j := by decide +kernel
  rw [hv]
  exact hq _ _ _

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
