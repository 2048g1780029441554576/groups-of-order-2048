module
public import Gruppen2048.FlatVLimits
public import Gruppen2048.FlatVProducts

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

def anchor (x y : Addr i) := (changeBy y x)⁻¹ * changeBy x y

def Compatible (x y : Addr i) := occupied x y ∧ occupied y x ∧ composeAt x y = composeAt y x

instance (x y : Addr i) : Decidable (Compatible x y) := by unfold Compatible occupied;infer_instance

theorem Compatible.cross {x y : Addr i} (h : Compatible x y) (hi : Active i) (a : i.N) :
    act y (act x a) * anchor x y = anchor x y * act x (act y a) := by
  have hh := comp_eq (products i hi) h.1
  rw [h.2.2,← comp_eq (products i hi) h.2.1] at hh
  have he := DFunLike.congr_fun hh a
  simp only [shift_apply,MonoidHom.comp_apply] at he
  have he' : act y (act x a) = (changeBy y x)⁻¹ *
      (changeBy x y*act x (act y a)*(changeBy x y)⁻¹)*changeBy y x := by rw [he];group
  rw [he',anchor]
  group

theorem act_inj : Function.Injective (act (i:=i)) := by
  intro x y he
  have he' : actionImg i x = actionImg i y := (act_view x).symm.trans
    ((congrArg view he).trans (act_view y))
  have hz : ∀ l, ∀ a b : Fin 8, rawZ l a = rawZ l b →
      decide (4 ≤ a.val) = decide (4 ≤ b.val) → a = b := by decide +kernel
  have hb : ∀ l, ∀ a b : Fin 8, rawB l a = rawB l b → a = b := by decide +kernel
  have hh : ∀ l, ∀ a b : Fin 4, rawH l a = rawH l b → a = b := by decide +kernel
  have ht : (book i).tagAt x = (book i).tagAt y := by
    apply Prod.ext
    · exact hz i.old _ _ (congrArg (fun u => u.Z.low) he') (congrArg (fun u => u.Z.flag) he')
    exact Prod.ext (hb i.old _ _ (congrArg (fun u => u.B.low) he'))
      (hh i.old _ _ (congrArg (fun u => u.H.low) he'))
  have hc := (book_test i).1.2
  exact Fin.ext ((hc x).2.symm.trans ((congrArg (book i).which ht).trans (hc y).2))

theorem pair_good (hi : Active i) {x y : Addr i} (hx : occupied x y) (hy : occupied y x)
    {d : i.N} (hd : d ∈ i.phi) (he : ∀ a, act y (act x a)*d = d*act x (act y a)) :
    Compatible x y := by
  let k := changeBy y x * d * (changeBy x y)⁻¹
  have hk : k ∈ i.phi := mul_mem (mul_mem (comp_phi (products i hi) _ _) hd)
    (inv_mem (comp_phi (products i hi) _ _))
  refine ⟨hx,hy,act_inj (Least.same (act_normal hi _).2.toLeast (act_normal hi _).2.toLeast hk ?_)⟩
  rw [← comp_eq (products i hi) hx,← comp_eq (products i hi) hy]
  have hu : (act y).comp (act x) = shifted ((act x).comp (act y)) d := by
    ext a
    exact eq_mul_inv_iff_mul_eq.mpr (he a)
  rw [hu,shift_shift,shift_shift]
  congr 1
  unfold k;group

theorem relation_match {r s : Step i.N} {d : i.N} (h : Step.Over r s d)
    {x y : Addr i} (hx : r.α = act x) (hy : s.α = act y) (hp : Compatible x y) (hi : Active i) :
    let k := (anchor x y)⁻¹ * d
    (k.low = 1 ∨ k.low = v) ∧ (k.flag && i.rho) = false := by
  have hc := h.cross
  rw [hx,hy] at hc
  apply center
  exact inner_diff (fun a => act x (act y a)) ((solo x).onto.comp (solo y).onto)
    (fun a => act y (act x a)) (hp.cross hi) hc

#print axioms products
end Gruppen2048.Flat.V
