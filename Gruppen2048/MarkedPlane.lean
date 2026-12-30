module

public import Gruppen2048.Marked
public import Gruppen2048.ScalarUpper

/-!
Eine alternierende Form mit ausgezeichneter Linearform zerlegen wir an
einer hyperbolischen Ebene. Die Linearform verschwindet entweder auf der
Ebene oder auf dem orthogonalen Komplement.
-/

@[expose] public section

namespace Gruppen2048.Binary.Marked

variable {d n : ℕ}

instance finite (d : ℕ) : Finite (Marked d) := by
  let f (p : Marked d) := ((p.l : Vec d → F), p.b)
  apply Finite.of_injective f
  rintro ⟨l,h,b,_,_,_⟩ ⟨l',h',b',_,_,_⟩ he
  have he1 : l = l' := DFunLike.coe_injective (congrArg Prod.fst he)
  have he2 : b = b' := congrArg Prod.snd he
  subst l' b'
  rfl

theorem bitOne {a : F} (h : a ≠ 0) : a = 1 :=
  (show ∀ x : F, x = 0 ∨ x = 1 by decide) a |>.resolve_left h

theorem exists_one (p : Marked d) : ∃ x, p.l x = 1 := by
  by_contra! h
  exact p.ne (LinearMap.ext fun x => by
    change p.l x = 0
    exact of_not_not fun hx => h x (bitOne hx))

theorem zero_left (p : Marked d) (x) : p.b 0 x = 0 := by
  have h := p.add 0 0 x
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem right (p : Marked d) (x y z) : p.b x (y+z) = p.b x y + p.b x z := by
  rw [p.symm x, p.add, p.symm y, p.symm z]

def form (p : Marked d) (x : Vec d) : Vec d →ₗ[F] F := AddMonoidHom.toZModLinearMap 2 {
  toFun := fun y => p.b y x
  map_zero' := p.zero_left _
  map_add' := fun a b => p.add a b x
}

theorem scalar (p : Marked d) (a : F) (x y) : p.b (a • x) y = a * p.b x y :=
  map_smul (p.form y) a x

def hyp (a b : F × F) := a.1 * b.2 + a.2 * b.1

def Plane (p : Marked (n+2)) (l : F × F → F) (r : Vec n → F)
    (b : Vec n → Vec n → F) : Prop :=
  ∃ e : ((F × F) × Vec n) ≃ₗ[F] Vec (n+2),
    (∀ a z, p.l (e (a,z)) = l a + r z) ∧
    ∀ a z a' z', p.b (e (a,z)) (e (a',z')) = hyp a a' + b z z'

theorem split (p : Marked (n+2)) (x y : Vec (n+2)) (hxy : p.b x y = 1) :
    ∃ j : Vec n →ₗ[F] Vec (n+2),
      (∀ z, p.b (j z) x = 0 ∧ p.b (j z) y = 0) ∧
      Plane p (fun a => a.1 * p.l x + a.2 * p.l y) (p.l.comp j)
        (fun z w => p.b (j z) (j w)) := by
  let proj := (p.form y).prod (p.form x)
  let s := ((LinearMap.id : F →ₗ[F] F).smulRight x).coprod
    ((LinearMap.id : F →ₗ[F] F).smulRight y)
  have px : proj x = (1,0) := Prod.ext hxy (p.alt x)
  have py : proj y = (0,1) := Prod.ext (p.alt y) ((p.symm y x).trans hxy)
  have hs (a : F × F) : proj (s a) = a := by
    change proj (a.1 • x + a.2 • y) = a
    rw [map_add, map_smul, map_smul, px, py]
    ext <;> simp
  obtain ⟨e,j,he,hj⟩ := ScalarUpper.split_map (n := n) proj s hs (by
    rw [Module.finrank_prod, Module.finrank_self])
  have ho (z) : p.b (j z) x = 0 ∧ p.b (j z) y = 0 :=
    ⟨congrArg Prod.snd (hj z), congrArg Prod.fst (hj z)⟩
  refine ⟨j,ho,e,?_,?_⟩
  · intro a z
    rw [he]
    change p.l (a.1 • x + a.2 • y + j z) = _
    simp only [map_add, map_smul, smul_eq_mul, LinearMap.comp_apply]
  · intro a z b w
    rw [he, he]
    change p.b (a.1 • x + a.2 • y + j z) (b.1 • x + b.2 • y + j w) = _
    have hx (a b : F) (w : Vec n) : p.b x (a • x + b • y + j w) = b := by
      rw [p.symm, p.add, p.add, p.scalar, p.scalar, p.alt, p.symm y x, hxy, (ho w).1]
      simp
    have hy (a b : F) (w : Vec n) : p.b y (a • x + b • y + j w) = a := by
      rw [p.symm, p.add, p.add, p.scalar, p.scalar, p.alt, hxy, (ho w).2]
      simp
    rw [p.add, p.add, p.scalar, p.scalar, hx, hy, p.symm (j z), p.add, p.add, p.scalar,
      p.scalar, p.symm x, p.symm y, (ho z).1, (ho z).2, p.symm (j w)]
    simp [hyp]

end Gruppen2048.Binary.Marked
