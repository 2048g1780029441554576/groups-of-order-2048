module
public import Gruppen2048.FlatWOuterZ

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
namespace Steps
variable {G D : Type} [Group G] [Group D]

def signature [DecidableEq G] (b z h : G) : ℕ :=
  let t := ⁅b,z⁆
  let c := decide (t*b ≠ b*t)
  let a := decide (z*t*z⁻¹ ≠ t^3*b^2*(t^2)^c.toNat)
  c.toNat + 2*a.toNat + 4*(decide (z^4 ≠ 1)).toNat +
    8*(decide (h*b ≠ b*h)).toNat + 16*(decide (h*h ≠ 1)).toNat

theorem signature_map [DecidableEq G] [DecidableEq D] (e : G →* D)
    (he : Function.Injective e) (b z h : G) :
    signature (e b) (e z) (e h) = signature b z h := by
  simp only [signature,← map_commutatorElement,← map_mul,← map_pow,← map_inv,ne_eq,
    he.eq_iff,map_eq_one_iff e he]

theorem signature_tbl : ∀ k : Fin 32, let i := indexAt k.val
    signature i.b i.Z i.H = k.val := by decide +kernel

theorem signature_base (u : Param) [DecidableEq (GroupOf u)] :
    signature (baseB u) (baseZ u) (baseH u) = (rowOf u.1.s.i).val := by
  rw [baseB,baseZ,baseH,signature_map _ (triple u).inj]
  have he := signature_tbl (rowOf u.1.s.i)
  dsimp only at he
  rw [row_index _ u.1.s.hi] at he
  exact he

theorem same_index {u v : Param} (e : GroupOf u ≃* GroupOf v)
    (hb : e (baseB u) = baseB v) (hz : e (baseZ u) = baseZ v)
    (hh : e (baseH u) = baseH v) : u.1.s.i = v.1.s.i := by
  classical
  have he := signature_map e.toMonoidHom e.injective (baseB u) (baseZ u) (baseH u)
  change signature (e (baseB u)) (e (baseZ u)) (e (baseH u)) = _ at he
  rw [hb,hz,hh,signature_base,signature_base] at he
  exact (row_index _ u.1.s.hi).symm.trans ((congrArg indexAt he.symm).trans (row_index _ v.1.s.hi))

#print axioms same_index
end Steps
end Gruppen2048.Flat.V
