module

public import Gruppen2048.QuarticFlatTurn
public import Gruppen2048.PcDouble
public import Gruppen2048.QuarticFlatCount

/-! Adjoin the lift of the nontrivial character value using the general
index-two construction. The square of this lift supplies the last
generator of the middle plane if the restriction has rank one. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble

variable {n : ℕ} (a : Point n) (b : Vec 2)

def Spans : Prop := ∀ w : Vec 2, ∃ v, w = a.p v ∨ w = a.p v + b

theorem spans_exists : ∃ b, a.Spans b := by
  obtain ⟨x,hx⟩ : ∃ x, a.p x ≠ 0 := by
    by_contra! h
    exact a.nz (LinearMap.ext h)
  obtain ⟨b,hb,hn⟩ : ∃ b : Vec 2, b ≠ 0 ∧ b ≠ a.p x := by
    let u : Vec 2 := ![1,0]
    let v : Vec 2 := ![0,1]
    by_cases h : u = a.p x
    · exact ⟨v,fun he => one_ne_zero (congrFun he 1),
        fun he => one_ne_zero (congrFun (he.trans h.symm) 1)⟩
    · exact ⟨u,fun he => one_ne_zero (congrFun he 0),h⟩
  refine ⟨b,fun w => ?_⟩
  rcases plane_vectors _ _ w hx hb (Ne.symm hn) with h|h|h|h
  · exact ⟨0,Or.inl (h.trans (map_zero _).symm)⟩
  · exact ⟨x,Or.inl h⟩
  · exact ⟨0,Or.inr (by rw [map_zero,zero_add,h])⟩
  · exact ⟨x,Or.inr h⟩

noncomputable def auto : a.Kernel ≃* a.Kernel :=
  { Equiv.ofBijective (a.turn b) (a.turn_bijective b) with map_mul' := a.turn_mul b }

theorem auto_twice (x) : a.auto b (a.auto b x) * a.root b = a.root b * x := a.turn_twice b x
theorem auto_root : a.auto b (a.root b) = a.root b := a.turn_root b

abbrev GroupOf := PcDouble.Model (a.auto b) (a.root b) (a.auto_twice b) (a.auto_root b)

noncomputable abbrev inc : a.Kernel →* a.GroupOf b :=
  PcDouble.incl (τ := a.auto b) (a.auto_twice b) (a.auto_root b)

noncomputable abbrev outer : a.GroupOf b :=
  PcDouble.gen (τ := a.auto b) (a.auto_twice b) (a.auto_root b)

instance : Finite a.Kernel := Nat.finite_of_card_ne_zero (by
  rw [Kernel.card]; exact pow_ne_zero _ (by decide +kernel))

theorem card : Nat.card (a.GroupOf b) = 2^(n+5) := by
  rw [GroupOf,card_model,Kernel.card,← pow_succ]

noncomputable def elt (w : Vec 2) (z t : F) : a.GroupOf b := ⟨⟨0,w,z,t⟩,false⟩

theorem elt_mul (w v : Vec 2) (z t z' t' : F) :
    a.elt b w z t * a.elt b v z' t' = a.elt b (w+v) (z+z') (t+t'+a.plane w v) := by
  rw [elt,elt,mk_ff,elt]
  congr 1
  change Kernel.product _ _ = _
  simp [Kernel.product,polar,plane,level,bil]

theorem elt_zero : a.elt b 0 0 0 = 1 := rfl

theorem square_elt (w : Vec 2) (z t : F) :
    a.elt b w z t ^ 2 = a.elt b 0 0 (a.plane w w) := by
  rw [sq,elt_mul,twice,tensor_add_self,tensor_add_self,zero_add]

theorem outer_elt (w : Vec 2) (z t : F) :
    a.outer b * a.elt b w z t * (a.outer b)⁻¹ = a.elt b w (z + a.polar b w) (t+z) := by
  change a.outer b * a.inc b ⟨0,w,z,t⟩ * _ = _
  rw [outer,inc,gen_conj]
  change a.inc b (a.turn b ⟨0,w,z,t⟩) = _
  simp only [turn,map_zero,add_zero,show ∀ v, a.plane v 0 = 0 by simp [plane]]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Point
