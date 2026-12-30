module

public import Gruppen2048.QuarticComplete

/-! Commutators of commuting elements in the quotient. Restricting to the
third layer gives a bilinear map on the first and third graded pieces. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model FactorModel
open scoped commutatorElement

variable {H : Type} [Group H] {d e h k : ℕ}

def skew (f : H → H → V k) (x y : H) := f x y / f y x

omit [Group H] in
theorem skew_swap (f : H → H → V k) (x y : H) : skew f x y = skew f y x := by
  have he := vector_sq (skew f y x)
  rw [sq] at he
  rw [← inv_eq_iff_mul_eq_one.mpr he,skew,skew,inv_div]

theorem skew_eq {f : H → H → V k} (hf : IsNormalizedCocycle f)
    (x y : FactorModel.Model hf) (hxy : Commute x.q y.q) :
    ⁅x,y⁆ = inclusion hf (skew f x.q y.q) := by
  have he : x * y = inclusion hf (skew f x.q y.q) * (y * x) := by
    refine FactorModel.Model.ext ?_ ?_
    · simp only [mul_k,inclusion_k,inclusion_q,hf.one_left,mul_one,skew]
      rw [mul_comm y.k x.k,mul_left_comm,div_mul_cancel]
    · rw [mul_q,mul_q,mul_q,inclusion_q,one_mul,hxy.eq]
  rw [commutatorElement_def,he,← mul_assoc (inclusion hf _),mul_inv_cancel_right,mul_inv_cancel_right]

theorem skew_mul {f : H → H → V k} (hf : IsNormalizedCocycle f)
    (x y z : H) (hy : Commute x y) (hz : Commute x z) :
    skew f x (y*z) = skew f x y * skew f x z := by
  let l := FactorModel.lift hf
  apply inclusion_injective hf
  have hc := Subgroup.mem_center_iff.mp
    (ker_le_center hf (inclusion_mem_ker hf (skew f x z))) (l y)
  rw [map_mul,← show ⁅l x,l y * l z⁆ = inclusion hf (skew f x (y*z)) from
    skew_eq hf (l x) (l y * l z) (hy.mul_right hz),commutatorElement_mul_right_eq_mul_conj,
    skew_eq hf (l x) (l y) hy,skew_eq hf (l x) (l z) hz]
  change inclusion hf (skew f x y) * l y * inclusion hf (skew f x z) * (l y)⁻¹ = _
  rw [mul_assoc _ (l y),hc,← mul_assoc,mul_inv_cancel_right]

variable {M : Type} [AddCommGroup M] {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} {s : Family d e} {u : L.Law B t}
    {f : Layers.Model u → Layers.Model u → V k}

theorem last_central (u : L.Law B t) (z : Vec h) (x : Layers.Model u) :
    Commute (lastElt u z) x := (last_comm u z x).symm

theorem last_add (u : L.Law B t) (a b : Vec h) :
    lastElt u (a+b) = lastElt u a * lastElt u b := by
  rw [lastElt,map_add,kernel_add]; rfl

theorem kernel_commute (u : L.Law B t) (a b : M) :
    Commute (kernelElt u a) (kernelElt u b) := by
  show kernelElt u a * kernelElt u b = kernelElt u b * kernelElt u a
  rw [← kernel_add,← kernel_add,add_comm]

variable (hf : IsNormalizedCocycle f)
include hf

theorem bracket_mul (z : Vec h) (x y : Layers.Model u) :
    bracket f z (x*y) = bracket f z x * bracket f z y :=
  skew_mul hf _ _ _ (last_central u z x) (last_central u z y)

theorem bracket_kernel (hu : Over u s) (hB : Full L.square B) (z : Vec h) (a : M) :
    bracket f z (kernelElt u a) = 1 := by
  let b : Layers.Model u →* V k := {
    toFun := bracket f z
    map_one' := by simp only [bracket,hf.one_left,hf.one_right,div_self']
    map_mul' := bracket_mul hf z }
  have le : series (Layers.Model u) 1 ≤ b.ker := by
    rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    change b (x ^ 2) = 1
    rw [map_pow,vector_sq]
  exact MonoidHom.mem_ker.mp (le (kernel_in_first hu hB a))

theorem bracket_linear (hu : Over u s) (hB : Full L.square B) :
    ∃ C : ActionData d h k, ∀ (x : Layers.Model u) z,
      C x.val.1 z = (bracket f z x).toAdd := by
  apply descend_action (fun x : Layers.Model u => x.val.1) (AddMonoidHom.id (Vec h))
    (fun x => ⟨Layers.Model.lift u x,rfl⟩) (fun z => ⟨z,rfl⟩)
    (fun _ _ => rfl) (fun x z => (bracket f z x).toAdd)
  · intro x y z
    exact congrArg Multiplicative.toAdd (bracket_mul hf z x y)
  · intro x a b
    change (skew f (lastElt u (a+b)) x).toAdd =
      (skew f (lastElt u a) x * skew f (lastElt u b) x).toAdd
    rw [last_add,skew_swap,skew_mul hf x _ _ (last_central u a x).symm
      (last_central u b x).symm,skew_swap f x (lastElt u a),skew_swap f x (lastElt u b)]
  · intro x a hx
    have he : x = kernelElt u x.val.2 := val_injective (Prod.ext hx rfl)
    rw [he,bracket_kernel hf hu hB]
    rfl
  · intro x a ha
    change a = 0 at ha
    simp [ha,bracket,lastElt,kernel_zero,hf.one_left,hf.one_right]

theorem square_linear (hu : Over u s) (hB : Full L.square B) :
    ∃ T : Vec h →ₗ[F] Vec k, ∀ z, T z = (square f z).toAdd := by
  apply descend_linear (fun z => (square f z).toAdd)
  · simp [square,lastElt,kernel_zero,hf.one_left]
  · intro a b
    let x := FactorModel.lift hf (lastElt u a)
    let y := FactorModel.lift hf (lastElt u b)
    have hc : Commute x y := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [bracket_eq hf x a rfl y]
      change inclusion hf (bracket f a (kernelElt u (L.inc b))) = 1
      rw [bracket_kernel hf hu hB,map_one]
    have he := hc.mul_pow 2
    rw [square_eq hf (x*y) (a+b) (last_add u a b).symm,square_eq hf x a rfl,
      square_eq hf y b rfl,← map_mul] at he
    exact congrArg Multiplicative.toAdd (inclusion_injective hf he)

end Gruppen2048.Binary.Fourth
