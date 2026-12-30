module

public import Gruppen2048.LayerBoundary

/-! Die lineare Änderung des Defekts beim Verschieben des gemeinsamen
Parameters g. Dessen Spalten brauchen keine volle Rangbedingung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e h k : ℕ} (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k)
    (g : Pair d → Vec h)

def carry : Cubic d k :=
  fun x y z => ∑ p : Pair d,
    (x p.val.1 * y p.val.1 * z p.val.2 + x p.val.1 * y p.val.2 * z p.val.2) • T (g p)

def phi : Cubic d k := carry T g + fun x y z => C x (bil g y z)

theorem carry_tri : IsTri (carry T g) := by
  constructor <;> intros <;> simp only [carry,Pi.add_apply,← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun p _ => smul_split _ ?_ <;> ring

theorem phi_tri : IsTri (phi T C g) := by
  apply (carry_tri T g).add
  constructor
  · intro x x' y z
    rw [map_add,LinearMap.add_apply]
  · intro x y y' z
    simp only [bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib,map_add]
  · intro x y z z'
    simp only [bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib,map_add]

theorem phi_obs (x y : Vec d) :
    obstruction (phi T C g) x y =
      T (pol (diag g) x y) + (C x (pol (diag g) x y) + C y (diag g x)) := by
  rw [phi,obstruction_add,pol_diag]
  apply congrArg₂ (· + ·)
  · simp only [obstruction,carry,bil,map_add,map_sum,map_smul]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simpa only [add_smul] using congrArg (fun t : F => t • T (g p))
      (beta_coefficient (x p.val.1) (y p.val.1) (x p.val.2) (y p.val.2))
  · rw [obstruction,map_add]
    rfl

theorem phi_add (g' : Pair d → Vec h) :
    phi T C (g+g') = phi T C g + phi T C g' := by
  funext x y z
  simp only [phi,carry,bil,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  abel

def liftG (x y : Vec d) : Third.Carrier T :=
  sectionLift (fun p => carrierPair T (g p) 0) x y

theorem liftG_proj (x y : Vec d) : carrierProj T (liftG T g x y) = bil g x y := by
  change (standardLayers T).proj (sectionLift _ x y) = _
  simp only [sectionLift,map_sum,bit_proj,standardLayers_proj,bil]

theorem liftG_delta (x y z : Vec d) :
    liftG T g x y + liftG T g (x+y) z - liftG T g x (y+z) - liftG T g y z =
      carrierInc T (carry T g x y z) := by
  let L := standardLayers T
  unfold liftG
  rw [sectionLift_delta _ (fun _ => L.fourth _),carry,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← L.dbl,L.bit_inc]
  rfl

theorem factor_shift (A : Datum d e h) (g' : Pair d → Vec h) (x y : Twist A.s) :
    (parent A (g+g')).factor x y =
      (parent A g).factor x y + bil g' (first A.s x) (first A.s y) := by
  have he (a : Pair d → Vec h) : (parent A a).factor x y =
      carrierFibre (carrierPair A.S x.1 0 + carrierPair A.S y.1 0 +
        A.kernel.inc (A.B x.2 y.1) + A.kernel.shifted A.start a x.2 y.2) := rfl
  have hl : bil (g+g') x.2 y.2 = bil g x.2 y.2 + bil g' x.2 y.2 := by
    simp only [bil,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  rw [he,he,shifted,shifted,hl,map_add,← add_assoc,← add_assoc,
    carrierFibre_add]
  change _ + carrierFibre (carrierPair A.S 0 _) +
    carrierTwist A.S _ (carrierBase (carrierPair A.S 0 _)) = _
  rw [carrierBase_pair,carrierTwist_zero_right,add_zero,carrierFibre_pair,add_assoc]
  rfl

end Gruppen2048.Binary.Fourth.Layer
