module

public import Gruppen2048.LayerParent

/-! Eine auf die Klasse-2-Gruppe aufgeblasene 3-Kokette ist genau dann
ein Rand, wenn sie nach Addition eines Defekts bereits auf V ein Rand ist.
Hier wird zunächst der Abstieg auf die beiden linearen Koeffizienten
der zweiten Schicht bewiesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e k : ℕ}

def middle (s : Family d e) : Chart (Twist s) (V d) e where
  π := { toFun := fun x => Multiplicative.ofAdd x.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
  j := firstFactor s
  s x := (0,x.toAdd)
  z x := x.1
  add a b := by
    change (a+b,(0 : Vec d)) = (a+b+cross s 0 0, (0 : Vec d)+0)
    simp [cross]
  comm a x := by
    change (a+x.1+cross s 0 x.2,0+x.2) = (x.1+a+cross s x.2 0,x.2+0)
    simp [cross,add_comm]
  zero := rfl
  one := rfl
  ker _ := rfl
  sec _ := rfl
  coord a x := by
    change a+x.1+cross s 0 x.2 = _
    simp [cross]
  norm _ := rfl
  split x := by
    change (x.1+0+cross s 0 x.2,0+x.2) = (x.1,x.2)
    simp [cross]

theorem middle_factor (s : Family d e) (x y : V d) :
    (middle s).factor x y = cross s x.toAdd y.toAdd := by
  change 0+0+cross s x.toAdd y.toAdd = _
  rw [zero_add,zero_add]

def multi (ω : Cubic d k) (x y z : V d) := ω x.toAdd y.toAdd z.toAdd

theorem multi_reduced {ω : Cubic d k} (hω : IsTri ω) : Reduced (multi ω) :=
  ⟨fun y z => isTri_apply_zero_left hω y.toAdd z.toAdd,
    fun x z => isTri_apply_zero_mid hω x.toAdd z.toAdd,
    fun x y => isTri_apply_zero_right hω x.toAdd y.toAdd⟩

structure Inflated (s : Family d e) (ω : Cubic d k) (c : Twist s → Twist s → Vec k) :
    Prop extends Normal c where
  law : ∀ x y z, diff c x y z = ω x.2 y.2 z.2

namespace Inflated

variable {s : Family d e} {ω : Cubic d k} {c : Twist s → Twist s → Vec k}
    (hc : Inflated s ω c) (hω : IsTri ω)

def comm (c : Twist s → Twist s → Vec k) (x : Twist s) (a : Vec e) :=
  c x ((middle s).j a) - c ((middle s).j a) x

include hc hω

theorem assoc (x y z : Twist s) (h : x.2 = 0 ∨ y.2 = 0 ∨ z.2 = 0) :
    c x y + c (x*y) z = c y z + c x (y*z) := by
  have he : ω x.2 y.2 z.2 = 0 := by
    rcases h with he | he | he
    · rw [he,isTri_apply_zero_left hω]
    · rw [he,isTri_apply_zero_mid hω]
    · rw [he,isTri_apply_zero_right hω]
  have hh := (hc.law x y z).trans he
  rwa [diff,sub_eq_zero,sub_eq_iff_eq_add] at hh

theorem comm_mul (x y : Twist s) (a : Vec e) :
    comm c (x*y) a = comm c x a + comm c y a := by
  let w := (middle s).j a
  have h₁ := hc.assoc hω w x y (.inl rfl)
  have h₂ := hc.assoc hω x w y (.inr (.inl rfl))
  have h₃ := hc.assoc hω x y w (.inr (.inr rfl))
  rw [(middle s).comm a x] at h₁
  rw [(middle s).comm a y] at h₂
  unfold comm
  rw [eq_sub_of_add_eq' h₃,eq_sub_of_add_eq' h₁.symm,eq_sub_of_add_eq' h₂.symm]
  abel

theorem comm_add (x : Twist s) (a b : Vec e) :
    comm c x (a+b) = comm c x a + comm c x b := by
  have h₁ := hc.assoc hω x ((middle s).j a) ((middle s).j b) (.inr (.inl rfl))
  have h₂ := hc.assoc hω ((middle s).j a) x ((middle s).j b) (.inl rfl)
  have h₃ := hc.assoc hω ((middle s).j a) ((middle s).j b) x (.inl rfl)
  rw [(middle s).comm a x] at h₂
  rw [(middle s).comm b x] at h₃
  unfold comm
  rw [(middle s).add,eq_sub_of_add_eq' h₁.symm,eq_sub_of_add_eq' h₃,eq_sub_of_add_eq' h₂.symm]
  abel

theorem comm_zero (x : Twist s) (a : Vec e) (hx : x.2 = 0) : comm c x a = 0 := by
  let f (z) := comm c ((middle s).j z) a
  have hf (u v) : f (u+v) = f u + f v := by
    unfold f
    rw [(middle s).add,hc.comm_mul hω]
  obtain ⟨g,hg⟩ := descend_linear f (by simp [f,comm,(middle s).zero,hc.left,hc.right]) hf
  have hz : g = 0 := by
    apply tensor_quad_ext s
    intro v
    rw [hg]
    let y : Twist s := (0,v)
    change comm c (firstFactor s (quad s y.2)) a = 0
    rw [← twist_square,sq,hc.comm_mul hω,twice]
  have he : x = (middle s).j x.1 := Prod.ext rfl hx
  exact (congrArg (fun y => comm c y a) he).trans ((hg _).symm.trans (by rw [hz]; rfl))

theorem input : ∃ (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k),
    (middle s).Input Multiplicative.toAdd S B (multi ω) c := by
  obtain ⟨B,hB⟩ := descend_action (first s) (AddMonoidHom.id (Vec e))
    (fun v => ⟨(0,v),rfl⟩) (fun z => ⟨z,rfl⟩) (fun _ _ => rfl)
    (comm c) (hc.comm_mul hω) (hc.comm_add hω) (hc.comm_zero hω)
    (fun x a ha => by
      change a = 0 at ha
      simp [ha,comm,(middle s).zero,hc.left,hc.right])
  let t (a b) := c ((middle s).j a) ((middle s).j b)
  have ht (x y z) : t x y + t (x+y) z = t y z + t x (y+z) := by
    simp only [t,(middle s).add]
    exact hc.assoc hω _ _ _ (.inl rfl)
  have h0 (a) : t 0 a = 0 := by simp [t,(middle s).zero,hc.left]
  have hadd (a b) : t (a+b) (a+b) = t a a + t b b := by
    have hh : t a b = t b a := sub_eq_zero.mp (hc.comm_zero hω ((middle s).j a) b rfl)
    rw [pair_diag t ht h0,pairPolar,hh,twice,add_zero]
  obtain ⟨S,hS⟩ := descend_linear (fun a => t a a) (h0 _) hadd
  exact ⟨S,B,hc.toNormal,hc.law,fun a => (hS a).symm,fun x a => (hB x a).symm⟩

end Inflated
end Gruppen2048.Binary.Fourth.Layer
