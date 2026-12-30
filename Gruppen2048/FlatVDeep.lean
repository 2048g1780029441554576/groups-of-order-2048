module
public import Gruppen2048.FlatVRadical

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open LastPair ThirdSingle
variable {G : Type} [Group G] [Finite G] {p : Frame G 6} {x : G}

namespace Rad
variable (d : Rad p)

theorem central₃ (hx : x ∈ series G 3) : Commute x d.h := by
  have aux {y : G} (hy : y ∈ series G 1) : Commute (y^2) d.h := by
    have hh : ⁅y,d.h⁆ ∈ series G 4 := by
      rw [← inv_mem_iff,commutatorElement_inv]
      exact d.pair₄ hy
    have he := br_first hh hy
    have hs := p.s.later (by decide : 2 ≤ 4) _ hh
    rw [p.stop,Subgroup.mem_bot] at he hs
    rw [← commutatorElement_eq_one_iff_commute,sq_br,he,hs,inv_one,one_mul]
  exact p.toTower.commute_span (MonoidHom.id G) d.h (by decide : 2 ≤ 3) p.hs p.ns
    (p.s _ p.hr) p.nv (aux p.hw) (aux (series_antitone (by decide : 1 ≤ 2) p.hr)) x hx

theorem deep₄ (x : G) : ⁅d.h,x⁆ ∈ series G 4 := by
  have h := (p.top_comm d.sq₅ x).commutator_eq
  rw [sq_br,(d.central₃ (d.deep x)).commutator_eq,inv_one,one_mul] at h
  apply (p.s.square_iff p.l₂ (by decide : 2 ≤ 3) p.l₃ (p.line 5 (by decide) (by decide)) (d.deep x)).mp
  rw [h]
  exact one_mem _

noncomputable def sign : G →* Multiplicative F where
  toFun x := Multiplicative.ofAdd (bit 4 ⁅d.h,x⁆)
  map_one' := by rw [commutatorElement_one_right,bit_identity]; rfl
  map_mul' x y := congrArg _ (p.l₄.right _ (d.deep₄ x) (d.deep₄ y))

theorem pair₅ (hx : x ∈ series G 1) : ⁅d.h,x⁆ ∈ series G 5 := by
  have he : series G 1 ≤ d.sign.ker := by
    apply (generated _).mpr
    constructor
    · intro a
      rw [MonoidHom.mem_ker,map_pow,pow_two]
      exact congrArg Multiplicative.ofAdd (twice _)
    intro a b
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  exact bit_zero.mp (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp (he hx)))

end Rad

end Gruppen2048.Flat.V
