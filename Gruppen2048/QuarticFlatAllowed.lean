module

public import Gruppen2048.QuarticFlatCarry

/-! Necessary and sufficient scalar conditions on a distinguished radical vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

def Allowed (a : Base d e) (l : Covec e) (s : F) (n : Covec d) : Prop :=
  (s = 0 ∧ ((∀ x, a.C x = 0 → n x = 0) ∨ (∀ x, a.C x = 0 → l (quad a.S x) = 0))) ∨
  (s = 1 ∧ ∃ m : Covec d, ∀ x, a.C x = 0 → l (quad a.S x) = m x*m x + n x*m x)

theorem Single.allowed (b : Single a j) : a.Allowed b.L b.s b.n := by
  rcases scalar_cases b.s with hs|hs
  · refine Or.inl ⟨hs,?_⟩
    by_cases h : ∃ v, a.C v = 0 ∧ b.n v = 1
    · obtain ⟨v,hv,hn⟩ := h
      exact Or.inr fun _ => b.vanishes hs hv hn
    exact Or.inl fun x hx => (scalar_cases _).resolve_right (fun he => h ⟨x,hx,he⟩)
  exact Or.inr ⟨hs,b.of_square hs⟩

theorem radical_cocycle {l : Covec e} {s : F} {n : Covec d} (h : a.Allowed l s n) :
    ∃ j, a.Law j ∧
      (∀ u v, j (firstFactor a.S u) (firstFactor a.S v) = s * (l u * l v)) ∧
      ∀ r x, a.c x = 0 → a.mix j r x = l r * n x.2 := by
  rcases h with ⟨rfl,hn|hq⟩|⟨rfl,m,hm⟩
  · refine ⟨fun _ _ => 0,⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,
      fun u v => (zero_mul _).symm,fun r x hx => ?_⟩
    simp [mix,skewBit,hn _ hx]
  · obtain ⟨b⟩ := a.readout_free l hq
    have hu : n (1 : a.Q).2 = 0 := map_zero n
    refine ⟨fun x y => b.u x * n y.2,
      a.product_law b.u (fun x => n x.2) b.one hu
        (fun _ _ hx hy => b.add hx hy) (fun _ _ _ _ => map_add n _ _),
      fun u v => ?_,fun r x _ => ?_⟩
    · change b.u _ * n 0 = _
      rw [map_zero,mul_zero,zero_mul]
    change b.u (firstFactor a.S r) * n x.2 + b.u x * n 0 = _
    rw [b.middle,map_zero,mul_zero,add_zero]
  · obtain ⟨j,hj,h0,he⟩ := a.high_cocycle l m n hm
    exact ⟨j,hj,fun u v => (h0 u v).trans (one_mul _).symm,he⟩

theorem clear_exists (a : Base d e) (r : Vec e) (l : Covec e) (hl : l r = 1)
    (hq : ∀ v, a.C v = 0 → quad a.S v = 0 ∨ quad a.S v = r) :
    ∃ p : a.Q → Vec e, p 1 = 0 ∧
      (∀ w, p (firstFactor a.S w) = w + l w • r) ∧
      (∀ x y, a.c x = 0 → a.c y = 0 → p (x*y) = p x + p y) := by
  let L : Vec e →ₗ[F] Vec e := LinearMap.id + l.smulRight r
  have he (v) (hv : a.C v = 0) : L (quad a.S v) = 0 := by
    rcases hq v hv with h|h
    · rw [h,map_zero]
    rw [h]
    change r + l r • r = 0
    rw [hl,one_smul,twice]
  have hi (i : Fin e) : Nonempty (Readout a ((coordForm i).comp L) (fun _ _ => 0)) :=
    a.readout_free _ (fun x hx => by rw [LinearMap.comp_apply,he _ hx,map_zero])
  let b := fun i => (hi i).some
  exact ⟨fun x i => (b i).u x,funext fun i => (b i).one,
    fun v => funext fun i => (b i).middle v,
    fun x y hx hy => funext fun i => (b i).add hx hy⟩

end Gruppen2048.Binary.Fourth.Flat.Base
