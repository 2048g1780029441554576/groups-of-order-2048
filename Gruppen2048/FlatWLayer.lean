module
public import Gruppen2048.FlatWFrame

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {G : Type} [Group G] [Finite G] {x y : G}

namespace Steps
def Has (P : G → Prop) (j : ℕ) :=
  ∀ x, P x → ∃ y, P y ∧ y*x⁻¹ ∈ series G j ∧ y*x⁻¹ ∉ series G (j+1)

theorem left {P : G → Prop} {j : ℕ} (h : P (y*x))
    (hm : y ∈ series G j) (hn : y ∉ series G (j+1)) :
    ∃ a, P a ∧ a*x⁻¹ ∈ series G j ∧ a*x⁻¹ ∉ series G (j+1) :=
  ⟨_,h,by simpa using hm,by simpa using hn⟩

theorem right {P : G → Prop} {j : ℕ} (h : P (x*y))
    (hm : y ∈ series G j) (hn : y ∉ series G (j+1)) :
    ∃ a, P a ∧ a*x⁻¹ ∈ series G j ∧ a*x⁻¹ ∉ series G (j+1) :=
  ⟨_,h,(inferInstance : (series G j).Normal).conj_mem _ hm x,
    bit_one.mp (by rw [bit_conj];exact bit_one.mpr hn)⟩

theorem descend (p : Frame G 6) {P : G → Prop}
    (h₂ : Has P 2) (h₃ : Has P 3) (h₄ : Has P 4) (h₅ : Has P 5)
    (hx : P x) (hy : y*x⁻¹ ∈ series G 2) : P y := by
  have move {j : ℕ} (hj : 2 ≤ j) (hj' : j < 6) (h : Has P j)
      (e : ∃ a, P a ∧ y*a⁻¹ ∈ series G j) :
      ∃ a, P a ∧ y*a⁻¹ ∈ series G (j+1) := by
    obtain ⟨a,ha,hm⟩ := e
    by_cases hn : y*a⁻¹ ∈ series G (j+1)
    · exact ⟨_,ha,hn⟩
    obtain ⟨b,hb,hb',nb⟩ := h a ha
    have hh := mul_mem_of_index (p.line j hj hj').index hm (inv_mem hb') hn
      (by rw [inv_mem_iff];exact nb)
    exact ⟨_,hb,by simpa [mul_assoc] using hh⟩
  have e₃ := move le_rfl (by decide) h₂ ⟨_,hx,hy⟩
  have e₄ := move (by decide) (by decide) h₃ e₃
  have e₅ := move (by decide) (by decide) h₄ e₄
  obtain ⟨a,ha,he⟩ := move (by decide) (by decide) h₅ e₅
  rw [p.stop,Subgroup.mem_bot,mul_inv_eq_one] at he
  rwa [he]

theorem radical_coset (p : Frame G 6) (he : Nat.card (series G 1) = 128)
    (hx : x ∈ series G 1) (nx : x ∉ series G 2)
    (ax : p.toAxes.a x = 0) (bx : p.toAxes.b x = 0)
    (hy : y ∈ series G 1) (ny : y ∉ series G 2)
    (ay : p.toAxes.a y = 0) (by' : p.toAxes.b y = 0) :
    x*y⁻¹ ∈ series G 2 := by
  let D := (series G 2).subgroupOf (series G 1)
  let K := p.toAxes.plane.ker
  have hs : D ≤ K := by
    intro k hk
    change Multiplicative.ofAdd (p.toAxes.a k.val,p.toAxes.b k.val) = 1
    change k.val ∈ series G 2 at hk
    rw [p.toAxes.a_zero hk,p.toAxes.b_zero hk]
    rfl
  have hk : Nat.card K = 32 := by
    have hc := Subgroup.card_ker_mul_card_range p.toAxes.plane
    rw [MonoidHom.range_eq_top.mpr p.toAxes.plane_onto,Subgroup.card_top,Nat.card_congr
      (Multiplicative.toAdd : Multiplicative (F × F) ≃ _),Nat.card_prod,
      show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card],he] at hc
    unfold K
    omega
  have hd : Nat.card D = 16 := by
    unfold D
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (series_antitone (by decide : 1 ≤ 2) (G := G))).toEquiv,p.toTower.size le_rfl (by decide)]
    rfl
  have hi := Subgroup.relIndex_mul_card D K
  rw [inf_eq_left.mpr hs,hd,hk] at hi
  have mx : (⟨x,hx⟩ : series G 1) ∈ K := by
    change Multiplicative.ofAdd (p.toAxes.a x,p.toAxes.b x) = 1
    rw [ax,bx];rfl
  have my : (⟨y,hy⟩ : series G 1) ∈ K := by
    change Multiplicative.ofAdd (p.toAxes.a y,p.toAxes.b y) = 1
    rw [ay,by'];rfl
  exact mul_mem_of_index (show D.relIndex K = 2 by omega) mx (inv_mem my)
    nx (by simpa using (show (⟨y,hy⟩ : series G 1) ∉ D from ny))

theorem same_h {p : Frame G 6} (d : Rad p) (he : Nat.card (series G 1) = 128)
    {u : Param} (c : At u p.w p.z x) : x = d.h ∨ x = d.h * p.w^4 := by
  obtain ⟨hm,hn,ha,hb,hz⟩ := c.radical p
  have hd := radical_coset p he d.mem d.non d.a d.b hm hn ha hb
  have hs := p.toTower.terminal le_rfl (inv_mem hd) (by
    intro j _ _
    rw [show (d.h*x⁻¹)⁻¹ = x*d.h⁻¹ by group,
      (hz.mul_left d.hz.inv_left).commutator_eq]
    exact one_mem _)
  have hc := (inferInstance : (series G (6-1)).Normal).conj_mem _ hs d.h⁻¹
  rw [show d.h⁻¹ * (d.h*x⁻¹)⁻¹ * (d.h⁻¹)⁻¹ = d.h⁻¹*x by group] at hc
  obtain ⟨k,hk⟩ := p.top_power (w4 p).1 (w4 p).2 hc
  fin_cases k
  · left;simpa using (congrArg (d.h*·) hk)
  right;simpa using (congrArg (d.h*·) hk)

end Steps
end Gruppen2048.Flat.V
