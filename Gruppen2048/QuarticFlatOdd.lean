module

public import Gruppen2048.QuarticFlatRebuild

/-! On a three-dimensional middle space the odd refinement of the quotient plane is canonical. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d : ℕ} {a : Base d 3} (b : Pattern a)

def odd (r w : Vec 3) : F := if w = 0 ∨ w = r then 0 else 1

def mask (x y : F) : F := if x = 0 ∧ y = 0 then 0 else 1

theorem mask_add : ∀ i j k l : F,
    mask (i+k) (j+l) = mask i j + mask k l + (i*l + j*k) := by decide +kernel

theorem coordinates {j} (h : b.Realizes j) :
    ∃ (X Y : Covec 3), (∀ w, odd b.r w = mask (X w) (Y w)) ∧
      ∀ w v, a.pair j w v = X w * Y v + Y w * X v := by
  let D := alternating h.1
  obtain ⟨u,v,huv⟩ : ∃ u v, D u v = 1 := by
    by_contra! h0
    exact alternating_nonzero h.1 h.strong (LinearMap.ext fun u => LinearMap.ext fun v =>
      (scalar_cases _).resolve_right (h0 u v))
  have hs (x y) : D x y = D y x := pair_swap _ _
  have hz (x) : D x x = 0 := alternating_diag h.1 _
  have hr : D b.r = 0 := LinearMap.ext h.single.middle_killed
  let p : F × F × F → Vec 3 := fun t => t.1 • u + t.2.1 • v + t.2.2 • b.r
  have hx (t) : D v (p t) = t.1 := by
    simp [p,hs v u,huv,hz,hs v b.r,hr]
  have hy (t) : D u (p t) = t.2.1 := by
    simp [p,huv,hz,hs u b.r,hr]
  have hp : Function.Injective p := by
    rintro ⟨i,k,l⟩ ⟨i',k',l'⟩ he
    have hi : i = i' := (hx _).symm.trans ((congrArg (D v) he).trans (hx _))
    have hj : k = k' := (hy _).symm.trans ((congrArg (D u) he).trans (hy _))
    subst i'; subst k'
    have hh := congrArg b.l (add_left_cancel (show i • u + k • v + l • b.r =
      i • u + k • v + l' • b.r from he))
    rw [map_smul,map_smul,b.lr,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
    rw [hh]
  have ho : Function.Surjective p := ((Nat.bijective_iff_injective_and_card p).mpr
    ⟨hp,by rw [Nat.card_prod,Nat.card_prod,Module.natCard_eq_pow_finrank (K := F) (V := Vec 3),
      Nat.card_zmod,Module.finrank_pi,Fintype.card_fin]; rfl⟩).surjective
  refine ⟨D v,D u,fun w => ?_,fun w t => ?_⟩
  · have he : (D v w = 0 ∧ D u w = 0) ↔ w = 0 ∨ w = b.r := by
      constructor
      · obtain ⟨t,rfl⟩ := ho w
        rw [hx,hy]
        rintro ⟨h1,h2⟩
        rcases scalar_cases t.2.2 with h3|h3 <;> simp [p,h1,h2,h3]
      rintro (rfl|rfl)
      · exact ⟨map_zero _,map_zero _⟩
      rw [hs v b.r,hs u b.r,hr]; exact ⟨rfl,rfl⟩
    simp only [odd,mask,he]
  obtain ⟨i,rfl⟩ := ho w
  change D (p i) t = _
  rw [hx,hy]
  simp [p,hr]

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
