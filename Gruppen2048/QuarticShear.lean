module

public import Gruppen2048.QuarticMarked
public import Gruppen2048.QuarticPair

/-! A central change of the cubic quotient adds a cocycle inflated from
the first layer, up to a change of section of the top extension. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model

variable {G : Type} [Group G] {k : ℕ} {c : G → G → Vec k}

theorem exact_adjust (b : G → Vec k) : Exact (adjust c b) ↔ Exact c := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨b+a,fun x y => ?_⟩
    rw [← ha x y]
    simp only [adjust,Pi.add_apply]
    abel
  · rintro ⟨a,ha⟩
    refine ⟨a-b,fun x y => ?_⟩
    rw [← ha x y]
    simp only [adjust,Pi.sub_apply]
    abel

theorem Central.exchange (hc : Central c) (z x w y : G) (hw : x*w = w*x) :
    c (z*x) (w*y) = c x y + c z w + (c x w - c w x) +
      c (z*w) (x*y) - c z x - c w y := by
  have ha := hc.assoc z x (w*y)
  have hb := hc.assoc x w y
  rw [← mul_assoc x w y,hw,mul_assoc w x y] at ha
  rw [hw] at hb
  rw [eq_sub_of_add_eq' ha,← sub_eq_iff_eq_add'.mpr hb,
    eq_sub_of_add_eq' (hc.assoc w x y),← sub_eq_iff_eq_add'.mpr (hc.assoc z w (x*y))]
  abel

theorem of_normalized {f : G → G → V k} (hf : FactorModel.IsNormalizedCocycle f) :
    Central (fun x y => (f x y).toAdd) :=
  ⟨fun x => congrArg Multiplicative.toAdd (hf.one_left x),
   fun x => congrArg Multiplicative.toAdd (hf.one_right x),
   fun x y z => congrArg Multiplicative.toAdd (hf.assoc x y z)⟩

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r}
    {f : Layers.Model u → Layers.Model u → V 1} {g : Layers.Model v → Layers.Model v → V 1}

def push (u : L.Law B t) (l : Vec d →ₗ[F] Vec h) (x : Layers.Model u) :=
  lastElt u (l x.val.1) * x

theorem push_first (u : L.Law B t) (l : Vec d →ₗ[F] Vec h) (x : Layers.Model u) :
    (push u l x).val.1 = x.val.1 := by rw [push,lastElt,kernel_times]

theorem push_twice (u : L.Law B t) (l : Vec d →ₗ[F] Vec h) : Function.Involutive (push u l) := by
  intro x
  rw [push,push_first,push,← mul_assoc,← sq,last_square,one_mul]

def shear (u : L.Law B t) (l : Vec d →ₗ[F] Vec h) : Layers.Model u ≃* Layers.Model u where
  toFun := push u l
  invFun := push u l
  left_inv := push_twice u l
  right_inv := push_twice u l
  map_mul' x y := by
    unfold push
    rw [show (x*y).val.1 = x.val.1 + y.val.1 from rfl,map_add,last_add,
      mul_assoc,mul_assoc,← mul_assoc x,last_comm,mul_assoc]

theorem shear_first (u : L.Law B t) (l : Vec d →ₗ[F] Vec h) (x : Layers.Model u) :
    (shear u l x).val.1 = x.val.1 := push_first u l x

def transfer (g : Layers.Model v → Layers.Model v → V 1)
    (i : Layers.Model u ≃* Layers.Model v) (l : Vec d →ₗ[F] Vec h)
    (x : Layers.Model u) := (g (lastElt v (l (i x).val.1)) (i x)).toAdd

theorem difference_shear (f : Layers.Model u → Layers.Model u → V 1)
    (hg : FactorModel.IsNormalizedCocycle g) (i : Layers.Model u ≃* Layers.Model v)
    (l : Vec d →ₗ[F] Vec h) (x y : Layers.Model u) :
    adjust (difference f g (i.trans (shear v l))) (transfer g i l) x y =
      difference f g i x y + ((bracket g (l (i y).val.1) (i x)).toAdd -
        (g (lastElt v (l (i x).val.1)) (lastElt v (l (i y).val.1))).toAdd) := by
  have he := (of_normalized hg).exchange (lastElt v (l (i x).val.1)) (i x)
    (lastElt v (l (i y).val.1)) (i y) (last_comm v _ _)
  simp only [adjust,difference,transfer,MulEquiv.trans_apply,bracket,show ∀ a b : V 1, (a / b).toAdd = a.toAdd - b.toAdd from fun _ _ => rfl]
  change (f x y).toAdd - (g (lastElt v (l (i x).val.1) * i x)
    (lastElt v (l (i y).val.1) * i y)).toAdd + _ - _ - _ = _
  rw [he,map_mul i,show (i x*i y).val.1 = (i x).val.1 + (i y).val.1 from rfl,map_add,last_add]
  abel

end Gruppen2048.Binary.Fourth
