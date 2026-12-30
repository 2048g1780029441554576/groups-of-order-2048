module

public import Gruppen2048.FlatAxes
public import Mathlib.Tactic.LinearCombination

/-! Die Ebene W/Rad hat stets Dimension zwei. Bei e = 2 ist der Kern
der Abbildung Φ → 𝔽₂² genau P₂. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain LastPair

variable {G : Type} [Group G]

theorem casesF (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide +kernel

noncomputable section
namespace Axes

variable [Finite G] (p : Axes G) {w v : G}

theorem pair (hw : w ∈ series G 1) (hv : v ∈ series G 1) :
    bit 3 ⁅w,v⁆ = p.a w * p.b v + p.b w * p.a v := by
  have hs := p.s.first p.l₂ p.l₃
  have hm := p.square (show v*w ∈ series G 1 from mul_mem hv hw)
  have hc := br_first hw hv
  have hc' := (inferInstance : (series G 3).Normal).conj_mem _ hc v⁻¹
  rw [inv_inv] at hc'
  rw [mul_sq_eq,p.l₃.mul (mul_mem (hs _ hv) hc') (hs _ hw),p.l₃.mul (hs _ hv) hc',
      p.square hv,p.square hw,p.a_mul hv hw,p.b_mul hv hw] at hm
  have h : bit 3 (v⁻¹ * ⁅w,v⁆ * v) = bit 3 ⁅w,v⁆ := by
    simpa only [inv_inv] using bit_conj (i := 3) v⁻¹ ⁅w,v⁆
  rw [h] at hm
  linear_combination hm

theorem B_nonzero : ∃ v, p.B v = 1 := by
  obtain ⟨y,x,h⟩ := ThirdSingle.find_bracket p.l₂ (fun u => p.s.first p.l₂ p.l₃ _ u.property)
  have h' : bit 2 ⁅y^2,x⁆ = 1 := bit_one.mpr h
  rw [p.action (show y^2 ∈ series G 1 from pow_mem_series y 1),p.b_sq] at h'
  rcases casesF (p.B x) with hx|hx
  · rcases casesF (p.B y) with hy|hy
    · simp [hx,hy] at h'
    · exact ⟨y,hy⟩
  · exact ⟨x,hx⟩

theorem independent : ∃ v, p.A v = 0 ∧ p.B v = 1 := by
  obtain ⟨v,hv⟩ := p.B_nonzero
  rcases casesF (p.A v) with h|h
  · exact ⟨v,h,hv⟩
  · exact ⟨v*p.z,by rw [A_mul,h,A_z,twice],by rw [B_mul,hv,B_z,add_zero]⟩

theorem second : ∃ w ∈ series G 1, p.a w = 0 ∧ p.b w = 1 := by
  obtain ⟨v,hv,hb⟩ := p.independent
  rcases casesF (p.C v) with hc|hc
  · refine ⟨(v*p.z)^2 * p.z^2,mul_mem (pow_mem_series _ 1) (pow_mem_series _ 1),?_,?_⟩
    · rw [p.a_mul (show (v*p.z)^2 ∈ series G 1 from pow_mem_series _ 1)
        (show p.z^2 ∈ series G 1 from pow_mem_series _ 1),a_sq,C_mul,A_mul,hc,hv,C_z,A_z,a_z,
        zero_add,one_mul,twice]
    · rw [p.b_mul (show (v*p.z)^2 ∈ series G 1 from pow_mem_series _ 1)
        (show p.z^2 ∈ series G 1 from pow_mem_series _ 1),b_sq,b_sq,C_mul,B_mul,hc,hb,C_z,B_z,
        zero_add,add_zero,one_mul,one_mul,add_zero]
  · exact ⟨v^2,pow_mem_series v 1,by rw [a_sq,hv,mul_zero],by rw [b_sq,hc,hb,one_mul]⟩

def plane : series G 1 →* Multiplicative (F × F) where
  toFun w := Multiplicative.ofAdd (p.a w.val,p.b w.val)
  map_one' := by
    change Multiplicative.ofAdd (p.a 1,p.b 1) = _
    rw [p.a_zero (one_mem _),p.b_zero (one_mem _)]
    rfl
  map_mul' w v := by
    change Multiplicative.ofAdd (p.a (w.val*v.val),p.b (w.val*v.val)) = _
    rw [p.a_mul w.property v.property,p.b_mul w.property v.property]
    rfl

theorem plane_onto : Function.Surjective p.plane := by
  obtain ⟨w,hw,ha,hb⟩ := p.second
  let x : series G 1 := ⟨p.z^2,pow_mem_series _ 1⟩
  let y : series G 1 := ⟨w,hw⟩
  have hx : p.plane x = Multiplicative.ofAdd (1,0) := by
    change Multiplicative.ofAdd (p.a (p.z^2),p.b (p.z^2)) = _
    rw [a_z,b_sq,B_z,mul_zero]
  have hy : p.plane y = Multiplicative.ofAdd (0,1) := by
    change Multiplicative.ofAdd (p.a w,p.b w) = _
    rw [ha,hb]
  intro t
  obtain ⟨⟨u,v⟩,rfl⟩ := Multiplicative.ofAdd.surjective t
  rcases casesF u with rfl|rfl <;> rcases casesF v with rfl|rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨y,hy⟩
  · exact ⟨x,hx⟩
  · refine ⟨x*y,?_⟩
    rw [map_mul,hx,hy]
    exact congrArg Multiplicative.ofAdd (Prod.ext (add_zero _) (zero_add _))

theorem plane_ker (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    p.plane.ker = (series G 2).subgroupOf (series G 1) := by
  have hc := Subgroup.card_ker_mul_card_range p.plane
  rw [MonoidHom.range_eq_top.mpr p.plane_onto,Subgroup.card_top,Nat.card_congr
      (Multiplicative.toAdd : Multiplicative (F × F) ≃ _),Nat.card_prod,
      show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card],he] at hc
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    change Multiplicative.ofAdd (p.a x.val,p.b x.val) = 1
    change x.val ∈ series G 2 at hx
    rw [p.a_zero hx,p.b_zero hx]
    rfl
  · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (series_antitone (by decide : 1 ≤ 2) (G := G))).toEquiv]
    omega

def sign : G →* Multiplicative F where
  toFun x := Multiplicative.ofAdd (p.C x)
  map_one' := by rw [C,commutatorElement_one_right,bit_identity]; rfl
  map_mul' x y := congrArg _ (p.C_mul x y)

theorem sign_index : p.sign.ker.index = 2 := by
  have sur : Function.Surjective p.sign := by
    intro x
    obtain ⟨y,rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases casesF y with rfl|rfl
    · exact ⟨1,map_one _⟩
    · exact ⟨p.z,congrArg Multiplicative.ofAdd p.C_z⟩
  rw [Subgroup.index_ker,p.sign.range_eq_top.mpr sur,Subgroup.card_top,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative F ≃ _),Nat.card_eq_fintype_card,ZMod.card]

end Axes
end
end Gruppen2048.Flat
