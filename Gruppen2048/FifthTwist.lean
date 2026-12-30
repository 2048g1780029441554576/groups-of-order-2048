module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel

/-!
# Erweiterungen mit abelschem, nicht zentralem Kern

Zu einer Wirkung φ von Q auf der abelschen Gruppe A bilden die normierten
2-Kozykel eine abelsche Gruppe. Verträgliche Paare (α,ν) von Automorphismen
wirken additiv auf der Klassengruppe. Zwei Erweiterungen sind genau dann durch
einen Isomorphismus verbunden, der die Kerne erhält, wenn ihre Klassen in
derselben Bahn liegen. Die Fixpunkte eines Paares sind eine Untergruppe.
-/

@[expose] public section

namespace Gruppen2048.Fifth

/-- Hintereinanderausführung als multiplikative Struktur auf den Automorphismen. -/
instance autoGroup {A : Type} [AddCommGroup A] : Group (AddAut A) where
  mul e f := AddEquiv.trans f e
  one := AddEquiv.refl A
  inv e := AddEquiv.symm e
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel e := AddEquiv.ext e.symm_apply_apply

@[simp] theorem auto_one {A : Type} [AddCommGroup A] (a : A) : (1 : AddAut A) a = a := rfl

variable {Q A : Type} [Group Q] [AddCommGroup A] (φ : Q →* AddAut A)

theorem act_mul (x y : Q) (a : A) : φ (x*y) a = φ x (φ y a) := by rw [map_mul]; rfl
theorem act_one (a : A) : φ 1 a = a := by rw [map_one]; rfl

/-- Normierte 2-Kozykel. -/
def cocycles : AddSubgroup (Q → Q → A) where
  carrier := {f | (∀ x, f 1 x = 0) ∧ (∀ x, f x 1 = 0) ∧
    ∀ x y z, f x y + f (x*y) z = φ x (f y z) + f x (y*z)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨a,b,c⟩ ⟨a',b',c'⟩
    refine ⟨fun x => by simp [a,a'],fun x => by simp [b,b'],fun x y z => ?_⟩
    simp only [Pi.add_apply,map_add]
    rw [add_add_add_comm,c,c',add_add_add_comm]
  neg_mem' := by
    rintro f ⟨a,b,c⟩
    refine ⟨fun x => by simp [a],fun x => by simp [b],fun x y z => ?_⟩
    simp only [Pi.neg_apply,map_neg]
    rw [← neg_add,c,neg_add]

/-- Der Rand einer normierten 1-Kokette. -/
def edge (c : Q → A) (x y : Q) : A := c x + φ x (c y) - c (x*y)

theorem edge_mem {c : Q → A} (hc : c 1 = 0) : edge φ c ∈ cocycles φ := by
  refine ⟨fun x => by simp [edge,hc,act_one],fun x => by simp [edge,hc],fun x y z => ?_⟩
  simp only [edge,map_add,map_sub,act_mul,mul_assoc]
  abel

def edges : AddSubgroup (cocycles φ) where
  carrier := {f | ∃ c : Q → A, c 1 = 0 ∧ f.val = edge φ c}
  zero_mem' := ⟨0,rfl,by funext x y; simp [edge]⟩
  add_mem' := by
    rintro f g ⟨c,hc,hf⟩ ⟨d,hd,hg⟩
    refine ⟨c+d,by simp [hc,hd],?_⟩
    funext x y
    simp only [AddSubgroup.coe_add,Pi.add_apply,hf,hg,edge,map_add]
    abel
  neg_mem' := by
    rintro f ⟨c,hc,hf⟩
    refine ⟨-c,by simp [hc],?_⟩
    funext x y
    simp only [AddSubgroup.coe_neg,Pi.neg_apply,hf,edge,map_neg]
    abel

/-- Die Klassengruppe H²(Q,A). -/
abbrev Classes := cocycles φ ⧸ edges φ

variable {φ}

/-- Die Erweiterung zu einem Kozykel. -/
@[ext] structure Ext (f : cocycles φ) where
  a : A
  x : Q

namespace Ext

variable {f : cocycles φ}

instance : One (Ext f) := ⟨⟨0,1⟩⟩
instance : Mul (Ext f) := ⟨fun u v => ⟨u.a + φ u.x v.a + f.val u.x v.x,u.x*v.x⟩⟩
instance : Inv (Ext f) := ⟨fun u => ⟨-(φ u.x⁻¹ u.a) - f.val u.x⁻¹ u.x,u.x⁻¹⟩⟩

theorem mul_def (u v : Ext f) : u*v = ⟨u.a + φ u.x v.a + f.val u.x v.x,u.x*v.x⟩ := rfl
@[simp] theorem mul_x (u v : Ext f) : (u*v).x = u.x*v.x := rfl
@[simp] theorem mul_a (u v : Ext f) : (u*v).a = u.a + φ u.x v.a + f.val u.x v.x := rfl
@[simp] theorem one_x : (1 : Ext f).x = 1 := rfl
@[simp] theorem one_a : (1 : Ext f).a = 0 := rfl
@[simp] theorem inv_x (u : Ext f) : (u⁻¹).x = u.x⁻¹ := rfl
@[simp] theorem inv_a (u : Ext f) : (u⁻¹).a = -(φ u.x⁻¹ u.a) - f.val u.x⁻¹ u.x := rfl

instance : Group (Ext f) where
  mul_assoc u v w := by
    refine Ext.ext ?_ (mul_assoc _ _ _)
    have h := f.property.2.2 u.x v.x w.x
    simp only [mul_a,mul_x,map_add,act_mul]
    calc _ = u.a + φ u.x v.a + φ u.x (φ v.x w.a) + (f.val u.x v.x + f.val (u.x*v.x) w.x) := by abel
      _ = _ := by rw [h]; abel
  one_mul u := Ext.ext (by simp [f.property.1]) (one_mul _)
  mul_one u := Ext.ext (by simp [f.property.2.1]) (mul_one _)
  inv_mul_cancel u := Ext.ext (by simp only [mul_a,inv_a,inv_x,one_a]; abel) (inv_mul_cancel _)

def proj (f : cocycles φ) : Ext f →* Q where
  toFun := Ext.x
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem proj_apply (u : Ext f) : proj f u = u.x := rfl

def inc (f : cocycles φ) (a : A) : Ext f := ⟨a,1⟩
def sec (f : cocycles φ) (x : Q) : Ext f := ⟨0,x⟩

theorem inc_add (a b : A) : inc f (a+b) = inc f a * inc f b :=
  Ext.ext (by simp [inc,act_one,f.property.1]) (by simp [inc])

theorem mem_ker {u : Ext f} : u ∈ (proj f).ker ↔ u = inc f u.a :=
  ⟨fun h => Ext.ext rfl h,fun h => by rw [h]; rfl⟩

theorem inc_sec (a : A) (x : Q) : inc f a * sec f x = ⟨a,x⟩ :=
  Ext.ext (by simp [inc,sec,f.property.1]) (by simp [inc,sec])

theorem sec_mul (x y : Q) : sec f x * sec f y = inc f (f.val x y) * sec f (x*y) := by
  rw [inc_sec]; exact Ext.ext (by simp [sec]) rfl

theorem sec_inc (x : Q) (a : A) : sec f x * inc f a = inc f (φ x a) * sec f x := by
  rw [inc_sec]; exact Ext.ext (by simp [sec,inc,f.property.2.1]) (by simp [sec,inc])

theorem inc_injective : Function.Injective (inc f) := fun _ _ h => congrArg Ext.a h

end Ext

/-- Verträgliche Paare. -/
def pairs (φ : Q →* AddAut A) : Subgroup ((Q ≃* Q) × AddAut A) where
  carrier := {g | ∀ x a, g.2 (φ x a) = φ (g.1 x) (g.2 a)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x a
    change g.2 (h.2 (φ x a)) = φ (g.1 (h.1 x)) (g.2 (h.2 a))
    rw [hh,hg]
  inv_mem' := by
    intro g hg x a
    change g.2.symm (φ x a) = φ (g.1.symm x) (g.2.symm a)
    rw [AddEquiv.symm_apply_eq,hg,MulEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem pair_eq (g : pairs φ) (x : Q) (a : A) :
    g.val.2 (φ x a) = φ (g.val.1 x) (g.val.2 a) := g.property x a

theorem pair_symm (g : pairs φ) (x : Q) (a : A) :
    φ (g.val.1.symm x) (g.val.2.symm a) = g.val.2.symm (φ x a) :=
  ((g⁻¹).property x a).symm

def moveFun (g : pairs φ) (f : cocycles φ) : cocycles φ :=
  ⟨fun x y => g.val.2 (f.val (g.val.1.symm x) (g.val.1.symm y)),by
    refine ⟨fun x => by simp [f.property.1],fun x => by simp [f.property.2.1],fun x y z => ?_⟩
    have h := congrArg g.val.2 (f.property.2.2 (g.val.1.symm x) (g.val.1.symm y) (g.val.1.symm z))
    rw [map_add,map_add,g.property,MulEquiv.apply_symm_apply] at h
    simpa only [map_mul] using h⟩

instance : DistribMulAction (pairs φ) (cocycles φ) where
  smul := moveFun
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := Subtype.ext (by funext x y; exact map_zero g.val.2)
  smul_add g a b := Subtype.ext (by funext x y; exact map_add g.val.2 _ _)

theorem move_val (g : pairs φ) (f : cocycles φ) (x y : Q) :
    (g • f).val x y = g.val.2 (f.val (g.val.1.symm x) (g.val.1.symm y)) := rfl

theorem move_edges (g : pairs φ) {f : cocycles φ} (hf : f ∈ edges φ) : g • f ∈ edges φ := by
  obtain ⟨c,hc,he⟩ := hf
  refine ⟨fun x => g.val.2 (c (g.val.1.symm x)),by simp [hc],?_⟩
  funext x y
  rw [move_val,he]
  simp only [edge,map_sub,map_add,map_mul]
  rw [g.property,MulEquiv.apply_symm_apply]

def moveClass (g : pairs φ) : Classes φ →+ Classes φ :=
  QuotientAddGroup.map _ _ { toFun := fun f => g • f, map_zero' := smul_zero g, map_add' := smul_add g }
    (fun _ hf => move_edges g hf)

instance : DistribMulAction (pairs φ) (Classes φ) where
  smul g c := moveClass g c
  one_smul c := by obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective c; rfl
  mul_smul g h c := by obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective c; rfl
  smul_zero g := map_zero (moveClass g)
  smul_add g := map_add (moveClass g)

theorem move_mk (g : pairs φ) (f : cocycles φ) :
    g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk (g • f) := rfl

/-- Isomorphismen, die den Kern erhalten. -/
def SameKernel (f g : cocycles φ) : Prop :=
  ∃ e : Ext f ≃* Ext g, (Ext.proj f).ker.map e.toMonoidHom = (Ext.proj g).ker

open Ext

theorem same_of_edge (g : pairs φ) (f f' : cocycles φ) (c : Q → A) (hc : c 1 = 0)
    (h : ∀ x y, f'.val x y - (g • f).val x y = edge φ c x y) : SameKernel f f' := by
  let e : Ext f →* Ext f' := {
    toFun u := ⟨g.val.2 u.a - c (g.val.1 u.x),g.val.1 u.x⟩
    map_one' := Ext.ext (by simp [hc]) (by simp)
    map_mul' u v := by
      refine Ext.ext ?_ (map_mul g.val.1 _ _)
      have he := h (g.val.1 u.x) (g.val.1 v.x)
      rw [move_val,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,sub_eq_iff_eq_add] at he
      simp only [mul_a,mul_x,map_add,map_sub,map_mul,he,edge,pair_eq]
      abel }
  have hb : Function.Bijective e := by
    constructor
    · intro u v he
      have hx : u.x = v.x := g.val.1.injective (congrArg Ext.x he)
      have ha : g.val.2 u.a - c (g.val.1 u.x) = g.val.2 v.a - c (g.val.1 v.x) := congrArg Ext.a he
      rw [hx] at ha
      exact Ext.ext (g.val.2.injective (sub_left_injective ha)) hx
    · intro v
      refine ⟨⟨g.val.2.symm (v.a + c v.x),g.val.1.symm v.x⟩,Ext.ext ?_ ?_⟩
      · change g.val.2 (g.val.2.symm _) - c (g.val.1 (g.val.1.symm v.x)) = v.a
        rw [AddEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,add_sub_cancel_right]
      · exact MulEquiv.apply_symm_apply _ _
  refine ⟨MulEquiv.ofBijective e hb,?_⟩
  ext v
  obtain ⟨u,rfl⟩ := hb.2 v
  constructor
  · rintro ⟨w,hw,he⟩
    have : w = u := hb.1 he
    subst this
    change g.val.1 w.x = 1
    rw [show w.x = 1 from hw,map_one]
  · intro hu
    exact ⟨u,(map_eq_one_iff g.val.1 g.val.1.injective).mp hu,rfl⟩

theorem edge_of_same {f f' : cocycles φ} (h : SameKernel f f') :
    ∃ (g : pairs φ) (c : Q → A), c 1 = 0 ∧
      ∀ x y, f'.val x y - (g • f).val x y = edge φ c x y := by
  obtain ⟨e,he⟩ := h
  have hk (u : Ext f) : (e u).x = 1 ↔ u.x = 1 := by
    have : e u ∈ (proj f').ker ↔ u ∈ (proj f).ker := by
      rw [← he]; exact Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective
    exact this
  -- Abbildung auf dem Quotienten
  let α' : Q →* Q := {
    toFun x := (e (sec f x)).x
    map_one' := by
      have : sec f 1 = 1 := rfl
      rw [this,map_one]; rfl
    map_mul' x y := by
      have h1 := congrArg (fun u => (e u).x) (sec_mul (f := f) x y)
      simp only [map_mul,mul_x] at h1
      rw [(hk (inc f _)).mpr rfl,one_mul] at h1
      exact h1.symm }
  have hα (u : Ext f) : (e u).x = α' u.x := by
    have : u = inc f u.a * sec f u.x := (inc_sec _ _).symm
    conv_lhs => rw [this]
    rw [map_mul,mul_x,(hk (inc f _)).mpr rfl,one_mul]
    rfl
  have hαb : Function.Bijective α' := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      exact (hk (sec f x)).mp hx
    · intro y
      obtain ⟨u,hu⟩ := e.surjective (sec f' y)
      exact ⟨u.x,by rw [← hα,hu]; rfl⟩
  let α := MulEquiv.ofBijective α' hαb
  let ν' : A →+ A := {
    toFun a := (e (inc f a)).a
    map_zero' := by
      have : inc f 0 = 1 := rfl
      rw [this,map_one]; rfl
    map_add' a b := by
      rw [inc_add,map_mul,mul_a,(hk (inc f a)).mpr rfl,act_one,f'.property.1,add_zero] }
  have hν (a : A) : e (inc f a) = inc f' (ν' a) := Ext.ext rfl ((hk (inc f a)).mpr rfl)
  have hνb : Function.Bijective ν' := by
    constructor
    · intro a b hab
      exact inc_injective (e.injective (by rw [hν,hν,hab]))
    · intro b
      obtain ⟨u,hu⟩ := e.surjective (inc f' b)
      have hx : u.x = 1 := (hk u).mp (by rw [hu]; rfl)
      refine ⟨u.a,inc_injective (f := f') ?_⟩
      rw [← hν,← hu]
      exact congrArg e (Ext.ext rfl hx.symm)
  let ν : AddAut A := AddEquiv.ofBijective ν' hνb
  let c (x : Q) : A := -(e (sec f (α.symm x))).a
  have hs (x : Q) : e (sec f x) = ⟨-c (α x),α x⟩ :=
    Ext.ext (by simp [c]) rfl
  have hpair : (α,ν) ∈ pairs φ := by
    intro x a
    have h1 := congrArg e (sec_inc (f := f) x a)
    rw [map_mul,map_mul,hs,hν,hν] at h1
    have h2 := congrArg Ext.a h1
    simp only [mul_a,inc,act_one,f'.property.1,f'.property.2.1,add_zero] at h2
    rw [add_comm] at h2
    exact (add_right_cancel h2).symm
  refine ⟨⟨(α,ν),hpair⟩,c,?_,fun x y => ?_⟩
  · have : sec f (α.symm 1) = 1 := by rw [map_one]; rfl
    change -(e (sec f (α.symm 1))).a = 0
    rw [this,map_one,one_a,neg_zero]
  · obtain ⟨x,rfl⟩ := α.surjective x
    obtain ⟨y,rfl⟩ := α.surjective y
    have h1 := congrArg e (sec_mul (f := f) x y)
    rw [map_mul,map_mul,hs,hs,hs,hν] at h1
    have h2 := congrArg Ext.a h1
    simp only [mul_a,inc,act_one,f'.property.1,add_zero,map_neg] at h2
    rw [move_val]
    change _ - ν' (f.val (α.symm (α x)) (α.symm (α y))) = _
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,edge,← map_mul]
    have h3 : f'.val (α x) (α y) = ν' (f.val x y) + -c (α (x*y)) - (-c (α x) + -(φ (α x) (c (α y)))) :=
      eq_sub_of_add_eq' h2
    rw [h3]; abel

/-- Der Klassifikationssatz: Bahnen auf der Klassengruppe. -/
theorem same_iff (f f' : cocycles φ) : SameKernel f f' ↔
    ∃ g : pairs φ, g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk f' := by
  have key (g : pairs φ) : g • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk f' ↔
      ∃ c : Q → A, c 1 = 0 ∧ ∀ x y, f'.val x y - (g • f).val x y = edge φ c x y := by
    rw [move_mk,QuotientAddGroup.eq]
    constructor
    · rintro ⟨c,hc,he⟩
      refine ⟨c,hc,fun x y => ?_⟩
      rw [← he,sub_eq_neg_add]; rfl
    · rintro ⟨c,hc,he⟩
      refine ⟨c,hc,?_⟩
      funext x y
      rw [← he,sub_eq_neg_add]; rfl
  simp only [key]
  exact ⟨edge_of_same,fun ⟨g,c,hc,he⟩ => same_of_edge g f f' c hc he⟩

/-- Die Fixklassen eines Paares bilden eine Untergruppe. -/
def fixedClasses (g : pairs φ) : AddSubgroup (Classes φ) :=
  (moveClass g - AddMonoidHom.id _).ker

theorem mem_fixed (g : pairs φ) (c : Classes φ) : c ∈ fixedClasses g ↔ g • c = c := by
  change moveClass g c - c = 0 ↔ _
  exact sub_eq_zero

/-- Jede Gruppe mit abelschem Normalteiler ist eine solche Erweiterung. -/
theorem exists_ext {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ∀ a ∈ N, ∀ b ∈ N, Commute a b) (i : Multiplicative A ≃* N) (j : Q ≃* G ⧸ N) :
    ∃ (φ : Q →* AddAut A) (f : cocycles φ) (e : Ext f ≃* G),
      (proj f).ker.map e.toMonoidHom = N ∧ (∀ a, e (inc f a) = (i (.ofAdd a) : G)) ∧
      ∀ x, (QuotientGroup.mk (e (sec f x)) : G ⧸ N) = j x := by
  classical
  let ι (a : A) : G := i (.ofAdd a)
  have hι (a b : A) : ι (a+b) = ι a * ι b := by
    change ((i (.ofAdd a * .ofAdd b) : N) : G) = _
    rw [map_mul]; rfl
  have hinj : Function.Injective ι := fun a b h => i.injective (Subtype.ext h)
  have hm (a : A) : ι a ∈ N := (i _).property
  have hex (g : G) (hg : g ∈ N) : ∃ a, ι a = g :=
    ⟨(i.symm ⟨g,hg⟩).toAdd,congrArg Subtype.val (i.apply_symm_apply ⟨g,hg⟩)⟩
  let r (x : Q) : G := if x = 1 then 1 else Quotient.out (j x)
  have hr (x : Q) : (QuotientGroup.mk (r x) : G ⧸ N) = j x := by
    by_cases h : x = 1
    · simp [r,h]
    · simp only [r,ite_eq_right h]; exact Quotient.out_eq _
  have hr1 : r 1 = 1 := ite_eq_left rfl
  let χ : G →* AddAut A := {
    toFun g := {
      toFun a := (i.symm (MulAut.conjNormal g (i (.ofAdd a)))).toAdd
      invFun a := (i.symm (MulAut.conjNormal g⁻¹ (i (.ofAdd a)))).toAdd
      left_inv a := by simp
      right_inv a := by simp
      map_add' a b := by simp }
    map_one' := by ext a; simp
    map_mul' g h := by
      ext a
      change _ = (i.symm (MulAut.conjNormal g
        (i (i.symm (MulAut.conjNormal h (i (.ofAdd a))))))).toAdd
      rw [MulEquiv.apply_symm_apply]
      change (i.symm (MulAut.conjNormal (g*h) (i (.ofAdd a)))).toAdd = _
      rw [map_mul]; rfl }
  have hχ (g : G) (a : A) : ι (χ g a) = g * ι a * g⁻¹ := by
    change ((i (i.symm _) : N) : G) = _
    rw [MulEquiv.apply_symm_apply]; rfl
  have hχN (g : G) (hg : g ∈ N) : χ g = 1 := by
    ext a
    apply hinj
    rw [hχ,(hN g hg _ (hm a)).eq,mul_inv_cancel_right]; rfl
  let φ : Q →* AddAut A := (QuotientGroup.lift N χ (fun g hg => hχN g hg)).comp j.toMonoidHom
  have hφ (x : Q) (a : A) : ι (φ x a) = r x * ι a * (r x)⁻¹ := by
    have : φ x = χ (r x) := by
      change QuotientGroup.lift N χ (fun g hg => hχN g hg) (j x) = _
      rw [← hr x]; rfl
    rw [this,hχ]
  have hxy (x y : Q) : ∃ a, ι a * r (x*y) = r x * r y := by
    have : r x * r y * (r (x*y))⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,hr,hr,hr,map_mul,mul_inv_cancel]
    obtain ⟨a,ha⟩ := hex _ this
    exact ⟨a,by rw [ha,inv_mul_cancel_right]⟩
  choose f hf using hxy
  have hι0 : ι 0 = 1 := by
    have := hι 0 0
    rw [add_zero] at this
    exact (left_eq_mul.mp this)
  have hfc : f ∈ cocycles φ := by
    refine ⟨fun x => hinj ?_,fun x => hinj ?_,fun x y z => hinj ?_⟩
    · have h := hf 1 x
      rw [one_mul,hr1] at h
      rw [hι0]; exact mul_right_cancel h
    · have h := hf x 1
      rw [mul_one,hr1,mul_one] at h
      rw [hι0]; exact mul_eq_right.mp h
    · apply mul_right_cancel (b := r (x*y*z))
      rw [hι,hι,mul_assoc,hf,← mul_assoc,hf,hφ]
      calc r x * r y * r z = r x * (r y * r z) := mul_assoc _ _ _
        _ = r x * (ι (f y z) * r (y*z)) := by rw [hf]
        _ = r x * ι (f y z) * (r x)⁻¹ * (r x * r (y*z)) := by group
        _ = _ := by rw [← hf x (y*z),mul_assoc x,← mul_assoc _ (ι (f x (y*z)))]
  let e : Ext ⟨f,hfc⟩ →* G := {
    toFun u := ι u.a * r u.x
    map_one' := by change ι 0 * r 1 = 1; rw [hι0,hr1,one_mul]
    map_mul' u v := by
      change ι (u.a + φ u.x v.a + f u.x v.x) * r (u.x*v.x) = ι u.a * r u.x * (ι v.a * r v.x)
      rw [hι,hι,mul_assoc,hf,hφ]; group }
  have hx (u : Ext ⟨f,hfc⟩) : (QuotientGroup.mk (e u) : G ⧸ N) = j u.x := by
    change ((ι u.a * r u.x : G) : G ⧸ N) = _
    rw [QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff _).mpr (hm u.a),one_mul,hr]
  have hb : Function.Bijective e := by
    constructor
    · intro u v h
      have h1 : u.x = v.x := j.injective (by rw [← hx,← hx,h])
      change ι u.a * r u.x = ι v.a * r v.x at h
      rw [h1] at h
      exact Ext.ext (hinj (mul_right_cancel h)) h1
    · intro g
      obtain ⟨x,hxg⟩ := j.surjective (g : G ⧸ N)
      have : g * (r x)⁻¹ ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,hr,hxg,mul_inv_cancel]
      obtain ⟨a,ha⟩ := hex _ this
      exact ⟨⟨a,x⟩,by change ι a * r x = g; rw [ha,inv_mul_cancel_right]⟩
  refine ⟨φ,⟨f,hfc⟩,MulEquiv.ofBijective e hb,?_,fun a => ?_,fun x => hx _⟩
  · ext g
    obtain ⟨u,rfl⟩ := hb.2 g
    have h3 : e u ∈ N ↔ u.x = 1 := by
      rw [← QuotientGroup.eq_one_iff (N := N),hx,map_eq_one_iff j j.injective]
    refine Iff.trans ?_ h3.symm
    constructor
    · rintro ⟨w,hw,he⟩
      have : w = u := hb.1 he
      subst this
      exact hw
    · exact fun hu => ⟨u,hu,rfl⟩
  · change ι a * r 1 = _
    rw [hr1,mul_one]

end Gruppen2048.Fifth
