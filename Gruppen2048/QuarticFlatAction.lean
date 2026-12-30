module

public import Gruppen2048.QuarticFlatMass
public import Gruppen2048.CubicFoldHoms

/-! The small orbit problem uses a quadratic form on the kernel of C,
a nonzero map to the middle plane, and a vector of that plane. The
latter records a refinement of its unique nonsingular alternating form. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third Third.Interval

variable {n : ℕ}

structure Point (n : ℕ) where
  q : AllMaps n 1
  p : Vec n →ₗ[F] Vec 2
  nz : p ≠ 0
  r : Vec 2

theorem Point.ext {x y : Point n} (hq : x.q = y.q) (hp : x.p = y.p) (hr : x.r = y.r) :
    x = y := by
  cases x
  cases y
  congr

instance : Finite (Point n) := by
  let f : Point n → AllMaps n 1 × (Vec n → Vec 2) × Vec 2 := fun x => (x.q,x.p,x.r)
  apply Finite.of_injective f
  intro x y he
  simp only [f,Prod.mk.injEq] at he
  exact Point.ext he.1 (DFunLike.coe_injective he.2.1) he.2.2

def move (g : Changes n 2) (x : Point n) : Point n where
  q := changeMap (g.1,1) x.q
  p := g.2.toLinearMap.comp (x.p.comp g.1.symm.toLinearMap)
  nz := by
    intro he
    apply x.nz
    apply LinearMap.ext
    intro v
    have hh := LinearMap.congr_fun he (g.1 v)
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,g.1.symm_apply_apply,
      LinearMap.zero_apply] at hh
    exact g.2.injective (hh.trans (map_zero _).symm)
  r := g.2 x.r

instance : MulAction (Changes n 2) (Point n) where
  smul := move
  one_smul _ := Point.ext rfl (LinearMap.ext fun _ => rfl) rfl
  mul_smul _ _ _ := Point.ext rfl (LinearMap.ext fun _ => rfl) rfl

abbrev Orbits (n : ℕ) := Quotient (MulAction.orbitRel (Changes n 2) (Point n))

theorem fixed_iff (g : BasisChange n) (h : BasisChange 2) (x : Point n) :
    (g,h) • x = x ↔ (∀ v, (1 : BasisChange 1) (x.q.val v) = x.q.val (g v)) ∧
      x.p ∈ homs h.toLinearMap g ∧ h x.r = x.r := by
  constructor
  · intro he
    refine ⟨(change_iff (g,1) x.q x.q).mp (congrArg Point.q he),?_,congrArg Point.r he⟩
    intro v
    have hh := LinearMap.congr_fun (congrArg Point.p he) (g v)
    change h (x.p (g.symm (g v))) = x.p (g v) at hh
    rwa [g.symm_apply_apply] at hh
  · rintro ⟨hq,hp,hr⟩
    refine Point.ext ((change_iff (g,1) x.q x.q).mpr hq) (LinearMap.ext fun v => ?_) hr
    change h (x.p (g.symm v)) = x.p v
    rw [show h (x.p (g.symm v)) = x.p (g (g.symm v)) from hp _,g.apply_symm_apply]

def fixedEquiv (g : BasisChange n) (h : BasisChange 2) :
    MulAction.fixedBy (Point n) (g,h) ≃
      {q : AllMaps n 1 // ∀ v, (1 : BasisChange 1) (q.val v) = q.val (g v)} ×
      {p : homs h.toLinearMap g // p ≠ 0} × {r : Vec 2 // h r = r} where
  toFun x :=
    let he := (fixed_iff g h x.val).mp x.property
    (⟨x.val.q,he.1⟩,⟨⟨x.val.p,he.2.1⟩,fun hh => x.val.nz (congrArg Subtype.val hh)⟩,
      ⟨x.val.r,he.2.2⟩)
  invFun x :=
    ⟨⟨x.1.val,x.2.1.val.val,fun hh => x.2.1.property (Subtype.ext hh),x.2.2.val⟩,
      (fixed_iff g h _).mpr ⟨x.1.property,x.2.1.val.property,x.2.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Gruppen2048.Binary.Fourth.Flat
