module

public import Gruppen2048.QuarticFlatRecover

/-! A scalar coboundary and a character-preserving quotient map suffice for isomorphism. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {G H : Type} [Group G] [Group H]
variable {c : Base d e} {b : Projection a G} {b' : Projection c H}
variable {j : a.Q → a.Q → F} {j' : c.Q → c.Q → F}

def Related (a c : Base d e) (j : a.Q → a.Q → F) (j' : c.Q → c.Q → F) : Prop :=
  ∃ (P : a.Q ≃* c.Q) (f : a.Q → F), (∀ x, c.c (P x) = a.c x) ∧ f 1 = 0 ∧
    ∀ x y, a.c x = 0 → a.c y = 0 → j x y + f (x*y) = f x + f y + j' (P x) (P y)

def Projection.pull (b' : Projection c H) (P : a.Q ≃* c.Q)
    (hp : ∀ x, c.c (P x) = a.c x) : Projection a H where
  p := P.symm.toMonoidHom.comp b'.p
  surj := P.symm.surjective.comp b'.surj
  z := b'.z
  ker i t := by simp [b'.ker]
  cover x h := b'.cover x (P.symm.injective (h.trans (map_one P.symm).symm))
  inj := fun h => b'.inj h
  add := b'.add
  flip x i t := by
    change x * b'.z i t = b'.z i (t + a.c (P.symm (b'.p x)) * i) * x
    rw [← hp,P.apply_symm_apply,b'.flip]

theorem Related.iso (h : Related a c j j') (r : Reads b j) (r' : Reads b' j') :
    Nonempty (G ≃* H) := by
  obtain ⟨P,f,hp,h1,h⟩ := h
  let d := b'.pull P hp
  let g (x) := b'.z 0 (f x) * r'.f (P x)
  have he : Nonempty (Reads d j) := by
    refine ⟨⟨g,by simp [g,h1,b'.identity,r'.one],?_,?_⟩⟩
    · intro x
      change P.symm (b'.p (b'.z 0 (f x) * r'.f (P x))) = x
      rw [map_mul,b'.ker,r'.proj,one_mul,P.symm_apply_apply]
    · intro x y hx hy
      obtain ⟨z,hz⟩ := r'.mul (P x) (P y) (by rw [hp,hx]) (by rw [hp,hy])
      refine ⟨z,?_⟩
      change g x * g y = b'.z z (j x y) * g (x*y)
      dsimp only [g]
      rw [mul_assoc,b'.pass (r'.f _) (by rw [r'.proj,hp,hx]),hz,b'.add_right,b'.add_right,
        b'.add_right,map_mul,h x y hx hy,zero_add,zero_add,add_zero,add_assoc]
  obtain ⟨w,hw,hv⟩ := a.cosets
  let m : Recipe a := ⟨⟨w,hw,hv⟩,j,r.law⟩
  exact ⟨(Reads.recover m r).some.trans (Reads.recover m he.some).some.symm⟩

end Gruppen2048.Binary.Fourth.Flat.Base
