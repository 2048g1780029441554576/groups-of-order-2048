module

public import Gruppen2048.QuarticPair

/-! The two compatibility equations involving the last two layers.
They hold for an arbitrary central cocycle, before the final span test. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model FactorModel
open scoped commutatorElement

variable {M : Type} [AddCommGroup M] {d e h k : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}
    {u : L.Law B t} {f : Layers.Model u → Layers.Model u → V k}

theorem internal_linear (hf : IsNormalizedCocycle f) (hu : Over u s) (hB : Full L.square B) :
    ∃ D : ActionData e e k, ∀ a b,
      D (L.proj a) (L.proj b) = (skew f (kernelElt u a) (kernelElt u b)).toAdd := by
  obtain ⟨D,hD⟩ := descend_action (fun x : Multiplicative M => L.proj x.toAdd) L.proj
    (fun w => by obtain ⟨a,rfl⟩ := L.surj w; exact ⟨Multiplicative.ofAdd a,rfl⟩)
    L.surj (fun x y => map_add L.proj x.toAdd y.toAdd)
    (fun x b => (skew f (kernelElt u x.toAdd) (kernelElt u b)).toAdd)
    (by
      intro x y b
      change (skew f (kernelElt u (x.toAdd + y.toAdd)) _).toAdd = _
      rw [kernel_add,skew_swap,skew_mul hf _ _ _ (kernel_commute u _ _) (kernel_commute u _ _),
        skew_swap f (kernelElt u b) (kernelElt u x.toAdd),
        skew_swap f (kernelElt u b) (kernelElt u y.toAdd)]
      rfl)
    (by
      intro x a b
      rw [kernel_add,skew_mul hf _ _ _ (kernel_commute u _ _) (kernel_commute u _ _)]
      rfl)
    (by
      intro x b hx
      obtain ⟨z,hz⟩ := (L.exact _).mp hx
      rw [← hz]
      exact congrArg Multiplicative.toAdd (bracket_kernel hf hu hB z b))
    (by
      intro x b hb
      obtain ⟨z,rfl⟩ := (L.exact _).mp hb
      rw [skew_swap]
      exact congrArg Multiplicative.toAdd (bracket_kernel hf hu hB z x.toAdd))
  exact ⟨D,fun a b => hD (Multiplicative.ofAdd a) b⟩

structure Equations (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k) (D : ActionData e e k) : Prop where
  alt : ∀ w, D w w = 0
  first : ∀ v w, C v (S w) = T (B v w)
  second : ∀ v w, D (quad s v) w = T (B v w) + C v (B v w)

private theorem comm_square_left {G : Type} [Group G] (x y : G) :
    ⁅x ^ 2,y⁆ = ⁅x,⁅x,y⁆⁆ * ⁅x,y⁆ ^ 2 := by
  rw [sq x,commutatorElement_mul_left_eq_conj_mul,commutatorElement_def x ⁅x,y⁆,sq]
  simp only [mul_assoc,inv_mul_cancel_left]

private theorem inv_last (u : L.Law B t) (z : Vec h) : (lastElt u z)⁻¹ = lastElt u z :=
  inv_eq_iff_mul_eq_one.mpr (by rw [← sq,last_square])

theorem equations (hf : IsNormalizedCocycle f) (hu : Over u s) (hB : Full L.square B)
    {T : Vec h →ₗ[F] Vec k} {C : ActionData d h k} {D : ActionData e e k}
    (hT : ∀ z, T z = (square f z).toAdd)
    (hC : ∀ (x : Layers.Model u) z, C x.val.1 z = (bracket f z x).toAdd)
    (hD : ∀ a b, D (L.proj a) (L.proj b) =
      (skew f (kernelElt u a) (kernelElt u b)).toAdd) : Equations s L.square B T C D := by
  have hCv (v : Vec d) (z : Vec h) : C v z = (bracket f z (Layers.Model.lift u v)).toAdd :=
    hC (Layers.Model.lift u v) z
  constructor
  · intro w
    obtain ⟨a,rfl⟩ := L.surj w
    rw [hD,skew,div_self']
    rfl
  · intro v w
    obtain ⟨a,rfl⟩ := L.surj w
    let x := FactorModel.lift hf (Layers.Model.lift u v)
    let y := FactorModel.lift hf (kernelElt u a)
    have hq : (⁅y,x⁆).q = lastElt u (B v (L.proj a)) := by
      change projection hf ⁅y,x⁆ = _
      rw [map_commutatorElement,← commutatorElement_inv]
      change ⁅Layers.Model.lift u v,kernelElt u a⁆⁻¹ = _
      rw [kernel_comm,inv_last]; rfl
    have hc : Commute ⁅y,x⁆ y := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [bracket_eq hf _ _ hq y]
      change inclusion hf (bracket f _ (kernelElt u a)) = 1
      rw [bracket_kernel hf hu hB,map_one]
    have he := hc.symm.commutatorElement_pow_left 2
    have hy : (y ^ 2).q = lastElt u (L.square (L.proj a)) := by
      rw [sq,mul_q,← sq]; exact kernel_square u a
    rw [square_eq hf _ _ hq,bracket_eq hf _ _ hy] at he
    rw [hT,hCv v]
    exact congrArg Multiplicative.toAdd (inclusion_injective hf he.symm)
  · intro v w
    obtain ⟨a,rfl⟩ := L.surj w
    let x := FactorModel.lift hf (Layers.Model.lift u v)
    let y := FactorModel.lift hf (kernelElt u a)
    have hq : (⁅x,y⁆).q = lastElt u (B v (L.proj a)) := by
      change projection hf ⁅x,y⁆ = _
      rw [map_commutatorElement]
      exact kernel_comm u a (Layers.Model.lift u v)
    have hx : (x ^ 2).q = kernelElt u (t v v) := by
      rw [sq,mul_q,← sq]; exact lift_square u v
    have hw : Commute (x ^ 2).q y.q := by rw [hx]; exact kernel_commute u _ _
    have he := comm_square_left x y
    rw [skew_eq hf _ _ hw,← commutatorElement_inv ⁅x,y⁆ x,bracket_eq hf _ _ hq,
      square_eq hf _ _ hq,← map_inv,← map_mul,hx] at he
    have hi := inclusion_injective hf he
    rw [show (bracket f (B v (L.proj a)) x.q)⁻¹ = bracket f (B v (L.proj a)) x.q from
      inv_eq_iff_mul_eq_one.mpr (by rw [← sq,vector_sq]),mul_comm] at hi
    rw [show quad s v = L.proj (t v v) from (hu v v).symm,hD,hT,hCv v]
    exact congrArg Multiplicative.toAdd hi

end Gruppen2048.Binary.Fourth
