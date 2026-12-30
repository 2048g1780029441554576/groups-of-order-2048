module

public import Gruppen2048.QuarticFlatZero

/-! A cocycle vanishing against the middle subgroup descends to a vector-space cocycle. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

theorem kill_right (h : a.Law j)
    (hl : ∀ (r : Vec e) (x : a.Q), a.c x = 0 → j (firstFactor a.S r) x = 0)
    (hz : ∀ x, a.c x = 0 → j x x = 0) (r : Vec e) (x : a.Q) (hx : a.c x = 0) :
    j x (firstFactor a.S r) = 0 := by
  have hr := a.kills (a.first r)
  have he := square_shift h hx (a.first r)
  rw [hz _ (by rw [a.mul,hx,hr,zero_add]),hz _ hx,hz _ hr,zero_add,zero_add,skewBit,
    hl _ _ hx,add_zero] at he
  exact he.symm

theorem proj_exists (a : Base d e) :
    ∃ p : Vec d →ₗ[F] Vec d, (∀ v, a.C (p v) = 0) ∧ (∀ v, a.C v = 0 → p v = v) := by
  obtain ⟨w,_,hw⟩ := a.cosets
  let v := (w 1).2
  have hv : a.C v = 1 := hw 1
  refine ⟨LinearMap.id + a.C.smulRight v,fun x => ?_,fun x hx => ?_⟩
  · change a.C (x + a.C x • v) = 0
    rw [map_add,map_smul,hv,smul_eq_mul,mul_one,tensor_add_self]
  · change x + a.C x • v = x
    rw [hx,zero_smul,add_zero]

theorem residual (h : a.Law j)
    (hl : ∀ (r : Vec e) (x : a.Q), a.c x = 0 → j (firstFactor a.S r) x = 0)
    (hr : ∀ (r : Vec e) (x : a.Q), a.c x = 0 → j x (firstFactor a.S r) = 0) :
    ∃ f : Vec d → Vec d → F, Normal f ∧ (∀ x y, a.c x = 0 → a.c y = 0 → j x y = f x.2 y.2) ∧
      ((∀ x, a.c x = 0 → j x x = 0) → (∀ v, f v v = 0)) := by
  obtain ⟨p,hp,he⟩ := a.proj_exists
  let s : Vec d → a.Q := fun v => (0,p v)
  have hs (v) : a.c (s v) = 0 := hp v
  have h1 : s 0 = 1 := by dsimp only [s]; rw [map_zero]; rfl
  have hh (x : a.Q) (hx : a.c x = 0) : firstFactor a.S x.1 * s x.2 = x := by
    rw [a.tap_mul]
    change (x.1+0,p x.2) = x
    rw [he x.2 hx,add_zero]; rfl
  have hl' (r) (x y) (hx : a.c x = 0) (hy : a.c y = 0) :
      j (firstFactor a.S r * x) y = j x y := by
    have hu := h.2.2 (firstFactor a.S r) x y (a.kills (a.first _)) hx hy
    rwa [hl _ _ hx,hl _ _ (by rw [a.mul,hx,hy,zero_add]),zero_add,add_zero] at hu
  have hr' (r) (x y) (hx : a.c x = 0) (hy : a.c y = 0) :
      j x (firstFactor a.S r * y) = j x y := by
    have hu := h.2.2 x (firstFactor a.S r) y hx (a.kills (a.first _)) hy
    rw [hr _ _ hx,hl _ _ hy,zero_add,zero_add,central (a.first r),hl' r x y hx hy] at hu
    exact hu.symm
  let f := fun v w => j (s v) (s w)
  have hxy (x y) (hx : a.c x = 0) (hy : a.c y = 0) : j x y = f x.2 y.2 := by
    have hu := hl' x.1 (s x.2) y (hs _) hy
    have hv := hr' y.1 (s x.2) (s y.2) (hs _) (hs _)
    rw [hh x hx] at hu
    rw [hh y hy] at hv
    exact hu.trans hv
  refine ⟨f,⟨fun v => ?_,fun v => ?_,fun u v w => ?_⟩,hxy,fun hz v => hz _ (hs v)⟩
  · dsimp only [f]; rw [h1,h.1 _ (hs _)]
  · dsimp only [f]; rw [h1,h.2.1 _ (hs _)]
  have hu (x y) : a.c (s x * s y) = 0 := by rw [a.mul,hs,hs,zero_add]
  have hv (x y) : (s x * s y).2 = p (x+y) := (map_add p x y).symm
  have hw (x) : s (p x) = s x := by dsimp only [s]; rw [he _ (hp _)]
  have ha := h.2.2 _ _ _ (hs u) (hs v) (hs w)
  rw [hxy _ _ (hu _ _) (hs _),hxy _ _ (hs _) (hu _ _),hv,hv] at ha
  simp only [f,show ∀ x, (s x).2 = p x from fun _ => rfl,hw] at ha
  exact ha

end Gruppen2048.Binary.Fourth.Flat.Base
