module

public import Gruppen2048.QuarticGraded
public import Gruppen2048.CubicQuadratic
public import Gruppen2048.CubicSplit

/-! Removing the last arbitrary cochain. After a section change on the
abelian kernel, mixed products determine whether the difference descends
to the first quotient. Its remaining obstruction is a quadratic form. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {G H : Type} [Group G] [Group H] {k : ℕ}

structure Central (c : G → G → Vec k) : Prop where
  left : ∀ x, c 1 x = 0
  right : ∀ x, c x 1 = 0
  assoc : ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)

def adjust (c : G → G → Vec k) (b : G → Vec k) (x y : G) : Vec k :=
  c x y + b (x*y) - b x - b y

def Exact (c : G → G → Vec k) : Prop := ∃ b : G → Vec k, ∀ x y, adjust c b x y = 0

theorem Central.adjusted {c : G → G → Vec k} (hc : Central c) {b : G → Vec k} (hb : b 1 = 0) :
    Central (adjust c b) := by
  refine ⟨fun x => by simp [adjust,hc.left,hb],fun x => by simp [adjust,hc.right,hb],?_⟩
  intro x y z
  unfold adjust
  rw [mul_assoc,show c x y = c y z + c x (y*z) - c (x*y) z from
    eq_sub_of_add_eq (hc.assoc x y z)]
  abel

theorem Central.difference {f : G → G → V k} {g : H → H → V k}
    (hf : FactorModel.IsNormalizedCocycle f) (hg : FactorModel.IsNormalizedCocycle g)
    (U : V k ≃* V k) (i : G ≃* H) :
    Central (fun x y => (U (f x y)).toAdd - (g (i x) (i y)).toAdd) := by
  refine ⟨fun x => by simp [hf.one_left,hg.one_left],
    fun x => by simp [hf.one_right,hg.one_right],?_⟩
  intro x y z
  have ha := congrArg U (hf.assoc x y z)
  rw [map_mul,map_mul] at ha
  have hb := hg.assoc (i x) (i y) (i z)
  rw [map_mul i,map_mul i,sub_add_sub_comm,sub_add_sub_comm (U (f y z)).toAdd]
  exact congrArg₂ (· - ·) (congrArg Multiplicative.toAdd ha) (congrArg Multiplicative.toAdd hb)

theorem exact_difference {f : G → G → V k} {g : H → H → V k} (U : V k ≃* V k) (i : G ≃* H) :
    Exact (fun x y => (U (f x y)).toAdd - (g (i x) (i y)).toAdd) ↔
      ∃ b : G → V k, ∀ x y, U (f x y) * b (x*y) = b x * b y * g (i x) (i y) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun x => Multiplicative.ofAdd (b x),fun x y => Multiplicative.toAdd.injective ?_⟩
    change (U (f x y)).toAdd + b (x*y) = b x + b y + (g (i x) (i y)).toAdd
    have hh := hb x y
    unfold adjust at hh
    rw [sub_sub,sub_eq_zero,sub_add_eq_add_sub,sub_eq_iff_eq_add] at hh
    exact hh
  · rintro ⟨b,hb⟩
    refine ⟨fun x => (b x).toAdd,fun x y => ?_⟩
    rw [adjust,sub_sub,sub_eq_zero,sub_add_eq_add_sub,sub_eq_iff_eq_add]
    exact congrArg Multiplicative.toAdd (hb x y)

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {u : L.Law B t}
    {c : Layers.Model u → Layers.Model u → Vec k}

def sectionChange (c : Layers.Model u → Layers.Model u → Vec k) (a : M → Vec k)
    (x : Layers.Model u) : Vec k :=
  a x.val.2 - c (kernelElt u x.val.2) (lift u x.val.1)

def residual (c : Layers.Model u → Layers.Model u → Vec k) (a : M → Vec k) :=
  adjust c (sectionChange c a)

structure Mixed (c : Layers.Model u → Layers.Model u → Vec k) (a : M → Vec k) : Prop where
  zero : a 0 = 0
  kernel : ∀ m n, residual c a (kernelElt u m) (kernelElt u n) = 0
  action : ∀ v m, residual c a (lift u v) (kernelElt u m) = 0

variable {a : M → Vec k}

theorem residual_central (hc : Central c) (h0 : a 0 = 0) : Central (residual c a) := by
  apply hc.adjusted
  change a 0 - c 1 1 = 0
  rw [h0,hc.left,sub_self]

theorem residual_ordered (hc : Central c) (h0 : a 0 = 0) (m : M) (v : Vec d) :
    residual c a (kernelElt u m) (lift u v) = 0 := by
  rw [residual,adjust,sectionChange,kernel_times]
  simp only [sectionChange,lift,val_of,kernelElt,add_zero,h0]
  change c (kernelElt u m) (lift u v) + (a m - c (kernelElt u m) (lift u v)) -
    (a m - c (kernelElt u m) 1) - (0 - c 1 (lift u v)) = 0
  rw [hc.left,hc.right]
  abel

theorem Mixed.left (hm : Mixed c a) (hc : Central c) (m : M) (x : Layers.Model u) :
    residual c a (kernelElt u m) x = 0 := by
  have ha := (residual_central hc hm.zero).assoc (kernelElt u m)
    (kernelElt u x.val.2) (lift u x.val.1)
  rw [hm.kernel,← kernel_add,residual_ordered hc hm.zero,residual_ordered hc hm.zero,
    decompose,zero_add,zero_add] at ha
  exact ha.symm

theorem Mixed.invariant (hm : Mixed c a) (hc : Central c) (x y : Layers.Model u) :
    residual c a x y = residual c a (lift u x.val.1) y := by
  have ha := (residual_central hc hm.zero).assoc (kernelElt u x.val.2) (lift u x.val.1) y
  rwa [hm.left hc,hm.left hc,decompose,zero_add,add_zero] at ha

theorem Mixed.factor (hm : Mixed c a) (hc : Central c) (x y : Layers.Model u) :
    residual c a x y = residual c a (lift u x.val.1) (lift u y.val.1) := by
  have ha := (residual_central hc hm.zero).assoc (lift u x.val.1)
    (kernelElt u y.val.2) (lift u y.val.1)
  rw [hm.action,hm.left hc,decompose,zero_add,zero_add,hm.invariant hc (_ * _)] at ha
  have h1 : (lift u x.val.1 * kernelElt u y.val.2).val.1 = x.val.1 :=
    add_zero _
  rw [h1] at ha
  exact (hm.invariant hc x y).trans ha.symm

def reduced (c : Layers.Model u → Layers.Model u → Vec k) (a : M → Vec k) : Cochain d k :=
  fun x y => residual c a (lift u x) (lift u y)

theorem Mixed.reduced_assoc (hm : Mixed c a) (hc : Central c) (x y z : Vec d) :
    reduced c a x y + reduced c a (x+y) z = reduced c a y z + reduced c a x (y+z) := by
  have ha := (residual_central hc hm.zero).assoc (lift u x) (lift u y) (lift u z)
  rw [hm.factor hc (_ * _),hm.factor hc _ (_ * _)] at ha
  exact ha

theorem Mixed.columns (hm : Mixed c a) (hc : Central c) :
    ∃! q : Pair d → Vec k, ∀ v, diag q v = reduced c a v v :=
  pair_columns _ (hm.reduced_assoc hc) (fun x => (residual_central hc hm.zero).left (lift u x))

end Gruppen2048.Binary.Fourth
