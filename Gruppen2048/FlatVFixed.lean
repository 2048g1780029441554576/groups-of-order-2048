module
public import Gruppen2048.FlatVCanonical
public import Gruppen2048.FlatVRelations

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {a b : i.N →* i.N}

theorem weight_inj : Function.Injective (weight (i:=i)) := by
  intro a b he
  unfold weight at he
  have ha := num_lt (a i.b)
  have hb := num_lt (b i.b)
  have hc := num_lt (a i.H)
  have hd := num_lt (b i.H)
  exact Images.determine (num_inj (by omega)) (num_inj (by omega)) (num_inj (by omega))

theorem Least.same (ha : Least a) (hb : Least b) {k : i.N}
    (hk : k ∈ i.phi) (he : b = shifted a k) : a = b := weight_inj (ha.agree hb hk he)

theorem Least.fixed {r s : Step i.N} (hr : Least r.α) (hs : Least s.α) {k : i.N}
    (hk : k ∈ i.phi) (he : s.α = shifted r.α k) :
    r.α = s.α ∧ (k.low = 1 ∨ k.low = v) ∧ (k.flag && i.rho) = false := by
  have h := hr.same hs hk he
  refine ⟨h,center (fun y => ?_)⟩
  obtain ⟨x,rfl⟩ := r.onto y
  have hu : r.α x = k*r.α x*k⁻¹ := DFunLike.congr_fun (h.trans he) x
  exact (eq_mul_inv_iff_mul_eq.mp hu).symm

theorem inner_diff {N : Type} [Group N] (f : N → N) (hf : Function.Surjective f)
    (u : N → N) {x y : N} (hx : ∀ a, u a*x = x*f a) (hy : ∀ a, u a*y = y*f a)
    (b : N) : x⁻¹*y*b = b*(x⁻¹*y) := by
  obtain ⟨a,rfl⟩ := hf b
  rw [mul_assoc,← hy,← mul_assoc,show x⁻¹*u a = f a*x⁻¹ by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← hx,mul_inv_cancel_right],mul_assoc]

theorem sq_diff {r s : Step i.N} (he : r.α = s.α) :
    let k := r.q⁻¹*s.q
    (k.low = 1 ∨ k.low = v) ∧ (k.flag && i.rho) = false := by
  apply center
  exact inner_diff id Function.surjective_id (fun x => r.α (r.α x)) r.cross
    (by rw [he];exact s.cross)

theorem pair_diff {r s t u : Step i.N} {d e : i.N}
    (hd : Step.Over r s d) (he : Step.Over t u e)
    (hr : r.α = t.α) (hs : s.α = u.α) :
    let k := d⁻¹*e
    (k.low = 1 ∨ k.low = v) ∧ (k.flag && i.rho) = false := by
  apply center
  exact inner_diff (fun x => r.α (s.α x)) (r.onto.comp s.onto)
    (fun x => s.α (r.α x)) hd.cross (by rw [hr,hs];exact he.cross)
end Gruppen2048.Flat.V
