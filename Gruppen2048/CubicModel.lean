module

public import Gruppen2048.CubicGroup
public import Gruppen2048.CubicAbelian
public import Gruppen2048.CubicCompatible
public import Gruppen2048.PcShapeQuadratic

/-! Quadrate und Kommutatoren des abelschen Kerns in der konstruierten Gruppe. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}

def Over (_u : L.Law B t) (s : Family d e) : Prop :=
  ∀ x y, L.proj (t x y) = cross s x y

theorem over_iff (L : Layers M e h) (s : Family d e) (B : ActionData d e h) :
    (∃ t, ∃ u : L.Law B t, Over u s) ↔ Compatible s L.square B := by
  rw [compatible_iff_lift]
  exact ⟨fun ⟨t,u,ht⟩ => ⟨t,u.cocycle,ht,u.left,u.right⟩,
    fun ⟨t,hc,ht,hl,hr⟩ => ⟨t,⟨hc,hl,hr⟩,ht⟩⟩

namespace Model

open scoped commutatorElement

variable (u : L.Law B t)

def kernelElt (a : M) : Model u := of u (0,a)

def lastElt (z : Vec h) : Model u := kernelElt u (L.inc z)

def lift (x : Vec d) : Model u := of u (x,0)

theorem kernel_inj : Function.Injective (kernelElt u) :=
  fun _ _ he => congrArg (fun g : Model u => g.val.2) he

theorem last_inj : Function.Injective (lastElt u) := (kernel_inj u).comp L.inj

theorem kernel_zero : kernelElt u 0 = 1 := rfl

theorem kernel_add (a b : M) : kernelElt u (a+b) = kernelElt u a * kernelElt u b := by
  apply val_injective
  simp [kernelElt,extension,u.left]

theorem kernel_neg (a : M) : kernelElt u (-a) = (kernelElt u a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← kernel_add,neg_add_cancel,kernel_zero]

theorem kernel_square (a : M) : (kernelElt u a)^2 = lastElt u (L.square (L.proj a)) := by
  rw [sq,← kernel_add,lastElt,L.dbl]

theorem kernel_times (a : M) (g : Model u) :
    (kernelElt u a * g).val = (g.val.1,a + g.val.2) := by
  simp [kernelElt,extension,u.left]

theorem last_comm (z : Vec h) (g : Model u) : g * lastElt u z = lastElt u z * g := by
  apply val_injective
  rw [lastElt,kernel_times]
  simp [kernelElt,extension,L.proj_inc,u.right,add_comm]

theorem last_square (z : Vec h) : (lastElt u z)^2 = 1 := by
  rw [lastElt,sq,← kernel_add,L.inc_twice,kernel_zero]

theorem kernel_comm (a : M) (g : Model u) :
    ⁅g,kernelElt u a⁆ = lastElt u (B g.val.1 (L.proj a)) := by
  have he : g * kernelElt u a = lastElt u (B g.val.1 (L.proj a)) * (kernelElt u a * g) := by
    apply val_injective
    rw [lastElt,kernel_times,kernel_times]
    simp only [val_mul,kernelElt,val_of,extension,add_zero,u.right]
    congr 1
    abel
  rw [commutatorElement_def,he,mul_assoc,mul_assoc]
  simp [mul_assoc]

theorem decompose (g : Model u) : kernelElt u g.val.2 * lift u g.val.1 = g := by
  apply val_injective
  rw [kernel_times]
  simp [lift]

def down (hu : Over u s) : Model u →* Twist s where
  toFun g := (L.proj g.val.2,g.val.1)
  map_one' := by
    change (L.proj 0,(0 : Vec d)) = (0,0)
    rw [map_zero]
  map_mul' g k := by
    change (L.proj (g*k).val.2,(g*k).val.1) =
      (L.proj g.val.2 + L.proj k.val.2 + cross s g.val.1 k.val.1,g.val.1+k.val.1)
    rw [val_mul,extension]
    simp only [map_add,L.proj_inc,add_zero,hu _ _]

theorem down_surjective (hu : Over u s) : Function.Surjective (down u hu) := by
  rintro ⟨a,x⟩
  obtain ⟨b,rfl⟩ := L.surj a
  exact ⟨of u (x,b),rfl⟩

theorem down_eq_one (hu : Over u s) (g : Model u) :
    down u hu g = 1 ↔ ∃ z, lastElt u z = g := by
  change (L.proj g.val.2,g.val.1) = (0,0) ↔ _
  rw [Prod.mk.injEq,L.exact]
  constructor
  · rintro ⟨⟨z,hz⟩,hx⟩
    exact ⟨z,val_injective (Prod.ext hx.symm hz)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z,rfl⟩,rfl⟩

end Model

end Gruppen2048.Binary.Third.Layers
