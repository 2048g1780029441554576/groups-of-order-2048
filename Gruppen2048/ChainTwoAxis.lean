module

public import Gruppen2048.QuarticFlatCochain
public import Gruppen2048.FlatTest

/-! # Zwei vertauschte Achsen über einer beliebigen Gruppe

Verallgemeinerung von QuarticFlatBase/Induce/Recover/Inflate („vier“) von Twist-Quotienten auf beliebige Quotienten. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third

/-- Ein Charakter mit Werten in F₂ auf einer beliebigen Gruppe. -/
structure Base (Q : Type) [Group Q] where
  c : Q → F
  mul : ∀ x y, c (x*y) = c x + c y
  nz : ∃ x, c x = 1

namespace Base

variable {Q Q' : Type} [Group Q] [Group Q'] {a : Base Q} {G H : Type} [Group G] [Group H]

theorem one (a : Base Q) : a.c 1 = 0 := by
  have h := a.mul 1 1
  rwa [one_mul,left_eq_add] at h

theorem inv (a : Base Q) (x) : a.c x⁻¹ = a.c x := by
  have h := a.mul x x⁻¹
  rw [mul_inv_cancel,a.one] at h
  exact (CharTwo.add_eq_zero.mp h.symm).symm

theorem cosets (a : Base Q) : ∃ w : F → Q, w 0 = 1 ∧ ∀ b, a.c (w b) = b := by
  obtain ⟨x,hx⟩ := a.nz
  refine ⟨fun b => if b = 0 then 1 else x,if_pos rfl,fun b => ?_⟩
  rcases scalar_cases b with rfl | rfl
  · dsimp only; rw [if_pos rfl,a.one]
  · dsimp only; rw [ite_eq_right one_ne_zero,hx]

structure Projection (a : Base Q) (G : Type) [Group G] where
  p : G →* Q
  surj : Function.Surjective p
  z : F → F → G
  ker : ∀ i j, p (z i j) = 1
  cover : ∀ u, p u = 1 → ∃ i j, u = z i j
  inj : ∀ {i j k t}, z i j = z k t → i = k ∧ j = t
  add : ∀ i j k t, z i j * z k t = z (i+k) (j+t)
  flip : ∀ x i j, x * z i j = z i (j + a.c (p x) * i) * x

namespace Projection

variable (b : Projection a G)

theorem identity : b.z 0 0 = 1 :=
  mul_right_cancel (b := b.z 0 0) (by rw [b.add,zero_add,one_mul])

theorem square (i j) : b.z i j ^ 2 = 1 := by
  rw [sq,b.add,tensor_add_self,tensor_add_self,b.identity]

theorem fibres {x y : G} (h : b.p x = b.p y) : ∃ i j, x = b.z i j * y := by
  obtain ⟨i,j,h'⟩ := b.cover (x*y⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
  exact ⟨i,j,mul_inv_eq_iff_eq_mul.mp h'⟩

theorem add_right (i j k t) (u : G) : b.z i j * (b.z k t * u) = b.z (i+k) (j+t) * u := by
  rw [← mul_assoc,b.add]

theorem pass (x : G) (hx : a.c (b.p x) = 0) (i j) (u : G) :
    x * (b.z i j * u) = b.z i j * (x*u) := by
  rw [← mul_assoc,b.flip,hx,zero_mul,add_zero,mul_assoc]

theorem section_exists : ∃ f : Q → G, f 1 = 1 ∧ ∀ x, b.p (f x) = x := by
  classical
  exact ⟨fun x => if x = 1 then 1 else (b.surj x).choose,by simp,
    fun x => by dsimp only; split <;> [simp_all; exact (b.surj x).choose_spec]⟩

end Projection

def Law (a : Base Q) (j : Q → Q → F) : Prop :=
  (∀ x, a.c x = 0 → j 1 x = 0) ∧ (∀ x, a.c x = 0 → j x 1 = 0) ∧
  ∀ x y z, a.c x = 0 → a.c y = 0 → a.c z = 0 → j x y + j (x*y) z = j y z + j x (y*z)

structure Reads (b : Projection a G) (j : Q → Q → F) where
  f : Q → G
  one : f 1 = 1
  proj : ∀ x, b.p (f x) = x
  mul : ∀ x y, a.c x = 0 → a.c y = 0 → ∃ z, f x * f y = b.z z (j x y) * f (x*y)

theorem Projection.read (b : Projection a G) : ∃ j, Nonempty (Reads b j) := by
  obtain ⟨f,h1,hp⟩ := b.section_exists
  have he (x y) := b.fibres (x := f x * f y) (y := f (x*y)) (by rw [map_mul,hp,hp,hp])
  choose k j h using he
  exact ⟨j,⟨⟨f,h1,hp,fun x y _ _ => ⟨k x y,h x y⟩⟩⟩⟩

theorem Reads.law {b : Projection a G} {j} (r : Reads b j) : a.Law j := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,h⟩ := r.mul 1 x a.one hx
    rw [r.one,one_mul,one_mul] at h
    exact (b.inj ((mul_right_cancel (h.symm.trans (one_mul _).symm)).trans b.identity.symm)).2
  · intro x hx
    obtain ⟨_,h⟩ := r.mul x 1 hx a.one
    rw [r.one,mul_one,mul_one] at h
    exact (b.inj ((mul_right_cancel (h.symm.trans (one_mul _).symm)).trans b.identity.symm)).2
  · intro x y z hx hy hz
    obtain ⟨_,h⟩ := r.mul x y hx hy
    obtain ⟨_,k⟩ := r.mul y z hy hz
    obtain ⟨_,l⟩ := r.mul (x*y) z (by rw [a.mul,hx,hy,zero_add]) hz
    obtain ⟨_,m⟩ := r.mul x (y*z) hx (by rw [a.mul,hy,hz,zero_add])
    have hh := mul_assoc (r.f x) (r.f y) (r.f z)
    rw [h,k,mul_assoc,l,b.pass (r.f x) (by rw [r.proj,hx]),m,b.add_right,b.add_right,mul_assoc x] at hh
    exact (b.inj (mul_right_cancel hh)).2

end Gruppen2048.Chain.Two.Base


namespace Gruppen2048.Chain.Two.Base

open Gruppen2048.Binary Gruppen2048.Binary.Third

variable {Q Q' : Type} [Group Q] [Group Q'] {a : Base Q} {G H : Type} [Group G] [Group H]

structure Weights (a : Base Q) where
  w : F → Q
  one : w 0 = 1
  val : ∀ t, a.c (w t) = t

namespace Weights

variable (r : Weights a)

def step (t : F) (x : Q) := r.w t * x * (r.w (t+a.c x))⁻¹

theorem inner (t x) : a.c (r.step t x) = 0 := by
  rw [step,a.mul,a.mul,a.inv,r.val,r.val,tensor_add_self]

theorem trivial (t) : r.step t 1 = 1 := by rw [step,a.one,add_zero,mul_one,mul_inv_cancel]

theorem zero {x} (hx : a.c x = 0) : r.step 0 x = x := by
  rw [step,hx,zero_add,r.one,one_mul,inv_one,mul_one]

theorem product (t x y) : r.step t x * r.step (t+a.c x) y = r.step t (x*y) := by
  simp only [step,a.mul,mul_assoc,inv_mul_cancel_left,add_assoc]

end Weights

structure Recipe (a : Base Q) extends Weights a where
  j : Q → Q → F
  law : a.Law j

namespace Recipe

variable (m : Recipe a)

def cost (x y : Q) (t : F) := m.j (m.step t x) (m.step (t+a.c x) y)

theorem left (x t) : m.cost 1 x t = 0 := by
  rw [cost,m.trivial,m.law.1 _ (m.inner _ _)]

theorem right (x t) : m.cost x 1 t = 0 := by
  rw [cost,m.trivial,m.law.2.1 _ (m.inner _ _)]

theorem assoc (x y z t) :
    m.cost x y t + m.cost (x*y) z t = m.cost y z (t+a.c x) + m.cost x (y*z) t := by
  have he := m.law.2.2 _ _ _ (m.inner t x) (m.inner (t+a.c x) y) (m.inner (t+a.c x+a.c y) z)
  rw [m.product,m.product] at he
  simpa only [cost,a.mul,add_assoc] using he

structure Model (m : Recipe a) where
  x : Q
  u : F → F

namespace Model

variable {m}

theorem ext {x y : m.Model} (hx : x.x = y.x) (hu : ∀ t, x.u t = y.u t) : x = y := by
  cases x; cases y; congr; exact funext hu

def product (x y : m.Model) : m.Model :=
  ⟨x.x*y.x,fun t => x.u t + y.u (t+a.c x.x) + m.cost x.x y.x t⟩

instance : Group m.Model where
  one := ⟨1,0⟩
  mul := product
  inv x := ⟨x.x⁻¹,fun t => -x.u (t+a.c x.x⁻¹) - m.cost x.x⁻¹ x.x t⟩
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    refine ext (mul_assoc _ _ _) (fun t => ?_)
    simp only [product,a.mul,add_assoc]
    linear_combination m.assoc x.x y.x z.x t
  one_mul x := by
    change product ⟨1,0⟩ x = x
    simp [product,a.one,m.left]
  mul_one x := by
    change product x ⟨1,0⟩ = x
    simp [product,m.right]
  inv_mul_cancel x := by
    refine ext (inv_mul_cancel x.x) fun t => ?_
    change -x.u (t+a.c x.x⁻¹) - m.cost x.x⁻¹ x.x t + x.u (t+a.c x.x⁻¹) + m.cost x.x⁻¹ x.x t = 0
    abel

instance [Finite Q] : Finite m.Model :=
  Finite.of_injective (fun x : m.Model => (x.x,x.u)) fun _ _ h =>
    ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))

end Model

def projection : Projection a m.Model where
  p := { toFun := Model.x, map_one' := rfl, map_mul' := fun _ _ => rfl }
  surj x := ⟨⟨x,0⟩,rfl⟩
  z i j := ⟨1,fun t => j + t*i⟩
  ker _ _ := rfl
  cover u h := by
    refine ⟨u.u 0 + u.u 1,u.u 0,Model.ext h (fun t => ?_)⟩
    change u.u t = u.u 0 + t * (u.u 0 + u.u 1)
    rcases scalar_cases t with rfl|rfl <;> simp [← add_assoc,tensor_add_self]
  inj := by
    intro i j k t h
    have h0 := congrArg (fun x : m.Model => x.u 0) h
    have h1 := congrArg (fun x : m.Model => x.u 1) h
    simp only [zero_mul,one_mul,add_zero] at h0 h1
    rw [h0] at h1
    exact ⟨add_left_cancel h1,h0⟩
  add i j k t := by
    change Model.product _ _ = _
    apply Model.ext (one_mul _)
    intro v
    simp only [Model.product,m.left,a.one,add_zero,mul_add]
    abel
  flip x i j := by
    change Model.product _ _ = Model.product _ _
    apply Model.ext ((mul_one _).trans (one_mul _).symm)
    intro v
    simp only [Model.product,m.left,m.right,a.one,add_zero,add_mul]
    abel

theorem reads : Nonempty (Reads m.projection m.j) := by
  refine ⟨⟨fun x => ⟨x,0⟩,rfl,fun _ => rfl,fun x y hx hy => ?_⟩⟩
  refine ⟨m.cost x y 1 + m.j x y,Model.ext (one_mul _).symm (fun t => ?_)⟩
  change 0 + 0 + m.cost x y t = m.j x y + t * (m.cost x y 1 + m.j x y) + 0 + m.cost 1 (x*y) t
  simp only [m.left,zero_add,add_zero]
  rcases scalar_cases t with rfl|rfl
  · rw [zero_mul,add_zero,cost,hx,zero_add,m.zero hx,m.zero hy]
  · rw [one_mul,add_comm (m.cost _ _ _),← add_assoc,tensor_add_self,zero_add]

end Gruppen2048.Chain.Two.Base.Recipe


namespace Gruppen2048.Chain.Two.Base

open Gruppen2048.Binary Gruppen2048.Binary.Third

variable {Q Q' : Type} [Group Q] [Group Q'] {a : Base Q} {G H : Type} [Group G] [Group H]

namespace Reads

variable {b : Projection a G} {j : Q → Q → F} (r : Reads b j)

theorem coords (x : G) : ∃ t i, x = b.z i t * r.f (b.p x) := by
  obtain ⟨i,t,h⟩ := b.fibres (r.proj (b.p x)).symm
  exact ⟨t,i,h⟩

noncomputable def score (x : G) := (r.coords x).choose

theorem score_eq {x : G} {i t} (h : x = b.z i t * r.f (b.p x)) : r.score x = t := by
  obtain ⟨k,hk⟩ := (r.coords x).choose_spec
  exact (b.inj (mul_right_cancel (hk.symm.trans h))).2

theorem score_mul (x y : G) (hx : a.c (b.p x) = 0) (hy : a.c (b.p y) = 0) :
    r.score (x*y) = r.score x + r.score y + j (b.p x) (b.p y) := by
  obtain ⟨u,hu⟩ := (r.coords x).choose_spec
  obtain ⟨v,hv⟩ := (r.coords y).choose_spec
  obtain ⟨k,hk⟩ := r.mul _ _ hx hy
  apply r.score_eq (i := u+v+k)
  rw [map_mul]
  conv => lhs; rw [hu,hv]
  rw [mul_assoc,b.pass (r.f _) (by rw [r.proj,hx]),hk,b.add_right,b.add_right]
  simp only [score,add_assoc]

variable (w : Weights a)

def via (x : G) (t : F) := r.f (w.w t) * x * (r.f (w.w (t+a.c (b.p x))))⁻¹

theorem via_proj (x t) : b.p (r.via w x t) = w.step t (b.p x) := by
  rw [via,map_mul,map_mul,map_inv,r.proj,r.proj,Weights.step]

theorem via_mul (x y t) :
    r.via w (x*y) t = r.via w x t * r.via w y (t+a.c (b.p x)) := by
  simp only [via,map_mul,a.mul,add_assoc,mul_assoc,inv_mul_cancel_left]

theorem via_axis (i k t) : r.score (r.via w (b.z i k) t) = k + t*i := by
  have he : r.via w (b.z i k) t = b.z i (k+t*i) := by
    rw [via,b.ker,a.one,add_zero,b.flip,r.proj,w.val,mul_inv_cancel_right]
  apply r.score_eq (i := i)
  rw [he,b.ker,r.one,mul_one]

noncomputable def toModel (m : Recipe a) (r : Reads b m.j) : G →* m.Model where
  toFun x := ⟨b.p x,fun t => r.score (r.via m.toWeights x t)⟩
  map_one' := by
    refine Recipe.Model.ext (map_one _) fun t => ?_
    have he := r.via_axis m.toWeights 0 0 t
    rw [b.identity,mul_zero,add_zero] at he
    exact he
  map_mul' x y := by
    refine Recipe.Model.ext (map_mul _ _ _) fun t => ?_
    change r.score (r.via m.toWeights (x*y) t) = r.score (r.via m.toWeights x t) +
      r.score (r.via m.toWeights y (t+a.c (b.p x))) + m.cost (b.p x) (b.p y) t
    rw [r.via_mul,r.score_mul _ _ (by rw [r.via_proj]; exact m.inner _ _)
      (by rw [r.via_proj]; exact m.inner _ _),r.via_proj,r.via_proj]
    rfl

theorem recover (m : Recipe a) (r : Reads b m.j) :
    Nonempty (G ≃* m.Model) := by
  have hi : Function.Injective (toModel m r) := by
    rw [injective_iff_map_eq_one]
    intro x h
    obtain ⟨i,k,rfl⟩ := b.cover x (congrArg Recipe.Model.x h)
    have hh (t) : k + t*i = 0 := (r.via_axis m.toWeights i k t).symm.trans
      (congrArg (fun u : m.Model => u.u t) h)
    have hk := hh 0
    rw [zero_mul,add_zero] at hk
    have hu := hh 1
    rw [hk,zero_add,one_mul] at hu
    rw [hu,hk,b.identity]
  have hs : Function.Surjective (toModel m r) := by
    intro x
    obtain ⟨g,hg⟩ := b.surj x.x
    let y := x * (toModel m r g)⁻¹
    have hy : y.x = 1 := by
      change x.x * (b.p g)⁻¹ = 1
      rw [hg,mul_inv_cancel]
    obtain ⟨i,k,hk⟩ := m.projection.cover y hy
    refine ⟨b.z i k * g,?_⟩
    rw [map_mul,← eq_mul_inv_iff_mul_eq]
    change toModel m r (b.z i k) = y
    rw [hk]
    exact Recipe.Model.ext (b.ker i k) fun t => r.via_axis m.toWeights i k t
  exact ⟨MulEquiv.ofBijective _ ⟨hi,hs⟩⟩

end Reads

end Gruppen2048.Chain.Two.Base


namespace Gruppen2048.Chain.Two.Base

open Gruppen2048.Binary Gruppen2048.Binary.Third

variable {Q Q' : Type} [Group Q] [Group Q'] {a : Base Q} {G H : Type} [Group G] [Group H]
variable {c : Base Q'} {b : Projection a G} {b' : Projection c H}
variable {j : Q → Q → F} {j' : Q' → Q' → F}

def Related (a : Base Q) (c : Base Q') (j : Q → Q → F) (j' : Q' → Q' → F) : Prop :=
  ∃ (P : Q ≃* Q') (f : Q → F), (∀ x, c.c (P x) = a.c x) ∧ f 1 = 0 ∧
    ∀ x y, a.c x = 0 → a.c y = 0 → j x y + f (x*y) = f x + f y + j' (P x) (P y)

def Projection.pull (b' : Projection c H) (P : Q ≃* Q')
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

end Gruppen2048.Chain.Two.Base
