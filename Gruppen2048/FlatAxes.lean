module

public import Gruppen2048.FlatBit

/-! Die ersten zwei Kommutatorzeichen und die von ihnen ausgezeichnete
Ebene in der zweiten Schicht. Die Beweise brauchen keine Wahl einer
Koordinatenbasis der Gruppe. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain LastPair

variable {G : Type} [Group G]

structure Start (G : Type) [Group G] : Prop where
  s : Skip G 2
  l₂ : Line G 2
  l₃ : Line G 3
  l₄ : Line G 4

structure Axes (G : Type) [Group G] extends Start G where
  t : G
  u : G
  z : G
  ht : t ∈ series G 2
  nt : t ∉ series G 3
  hu : u ∈ series G 3
  nu : u ∉ series G 4
  cz : ⁅t,z⁆ ∉ series G 4
  az : ⁅u,z⁆ ∉ series G 5

variable [Finite G]

theorem Start.axes (s : Start G) : Nonempty (Axes G) := by
  obtain ⟨t,ht,nt⟩ := Set.not_subset.mp s.l₂.strict
  obtain ⟨u,hu,nu⟩ := Set.not_subset.mp s.l₃.strict
  obtain ⟨v,hv⟩ := s.l₂.br_out s.l₃ s.s ht nt
  obtain ⟨w,hw⟩ := s.l₃.br_out s.l₄ (s.s.next (by decide)) hu nu
  by_cases ha : ⁅u,v⁆ ∈ series G 5
  · by_cases hc : ⁅t,w⁆ ∈ series G 4
    · refine ⟨⟨s,t,u,v*w,ht,nt,hu,nu,bit_one.mp ?_,bit_one.mp ?_⟩⟩
      · rw [s.l₃.right t (br_mem ht v) (br_mem ht w),bit_one.mpr hv,bit_zero.mpr hc,add_zero]
      · rw [s.l₄.right u (br_mem hu v) (br_mem hu w),bit_zero.mpr ha,bit_one.mpr hw,zero_add]
    · exact ⟨⟨s,t,u,w,ht,nt,hu,nu,hc,hw⟩⟩
  · exact ⟨⟨s,t,u,v,ht,nt,hu,nu,hv,ha⟩⟩

namespace Axes

noncomputable section

variable (p : Axes G) {v w : G}

def C (x : G) := bit 3 ⁅p.t,x⁆
def A (x : G) := bit 4 ⁅p.u,x⁆
def B (x : G) := bit 2 ⁅p.z^2,x⁆
def a (w : G) := bit 4 ⁅p.t,w⁆
def b (w : G) := bit 2 ⁅w,p.z⁆

omit [Finite G] in
@[simp] theorem C_z : p.C p.z = 1 := bit_one.mpr p.cz
omit [Finite G] in
@[simp] theorem A_z : p.A p.z = 1 := bit_one.mpr p.az
omit [Finite G] in
@[simp] theorem B_z : p.B p.z = 0 := by
  rw [B,((Commute.refl p.z).pow_left 2).commutator_eq,bit_identity]

theorem C_mul (v w : G) : p.C (v*w) = p.C v + p.C w :=
  p.l₃.right p.t (br_mem p.ht v) (br_mem p.ht w)

theorem A_mul (v w : G) : p.A (v*w) = p.A v + p.A w :=
  p.l₄.right p.u (br_mem p.hu v) (br_mem p.hu w)

theorem B_mul (v w : G) : p.B (v*w) = p.B v + p.B w :=
  p.l₂.right _ (ThirdSingle.square_bracket _ v) (ThirdSingle.square_bracket _ w)

theorem a_mul (hv : v ∈ series G 1) (hw : w ∈ series G 1) : p.a (v*w) = p.a v + p.a w :=
  p.l₄.right p.t (br_first p.ht hv) (br_first p.ht hw)

theorem b_mul (hv : v ∈ series G 1) (hw : w ∈ series G 1) : p.b (v*w) = p.b v + p.b w :=
  p.l₂.left p.z (br_mem hv _) (br_mem hw _)

omit [Finite G] in
theorem a_zero (hw : w ∈ series G 2) : p.a w = 0 := bit_zero.mpr (br_second p.ht hw)
omit [Finite G] in
theorem b_zero (hw : w ∈ series G 2) : p.b w = 0 := bit_zero.mpr (br_mem hw _)

theorem a_sq (x : G) : p.a (x^2) = p.C x * p.A x := by
  rw [a,p.l₄.right_sq (p.s.next (by decide)) (br_mem p.ht x),
    p.l₃.br p.l₄ p.hu p.nu (br_mem p.ht x) x]
  rfl

theorem pair_sq (hw : w ∈ series G 1) (x : G) : bit 3 ⁅w,x^2⁆ = bit 2 ⁅w,x⁆ * p.C x := by
  rw [p.l₃.right_sq p.s (br_mem hw _),p.l₂.br p.l₃ p.ht p.nt (br_mem hw _) x]
  rfl

theorem b_sq (x : G) : p.b (x^2) = p.C x * p.B x := by
  have hh := p.pair_sq (show x^2 ∈ series G 1 from pow_mem_series x 1) p.z
  rw [C_z,mul_one,bit_swap,p.pair_sq (show p.z^2 ∈ series G 1 from pow_mem_series p.z 1),mul_comm] at hh
  exact hh.symm

@[simp] theorem a_z : p.a (p.z^2) = 1 := by rw [a_sq,C_z,A_z,one_mul]

/-- Berechnung von [w²,x] modulo P₅ in zwei Reihenfolgen. -/
theorem square_law (hw : w ∈ series G 1) (x : G) :
    bit 3 (w^2) * p.A x = bit 2 ⁅w,x⁆ * p.a w + bit 2 ⁅w,x⁆ := by
  have h := br_mem hw x
  have hs := p.s.first p.l₂ p.l₃ _ hw
  have ht := p.l₃.br p.l₄ p.hu p.nu hs x
  have hb : bit 4 ⁅⁅w,x⁆,w⁆ = bit 2 ⁅w,x⁆ * p.a w :=
    p.l₂.scale (fun y => bit 4 ⁅y,w⁆)
      (fun _ hy _ hz => p.l₄.left w (br_first hy hw) (br_first hz hw))
      (fun _ hy => bit_zero.mpr (br_first hy hw)) p.ht p.nt h
  have he : bit 4 (⁅w,x⁆^2) = bit 2 ⁅w,x⁆ :=
    bit_eq (p.s.square_iff p.l₂ le_rfl p.l₂ p.l₄ h)
  rw [A,← ht,sq_br,p.l₄.mul (inv_mem (br_first h hw)) (p.s _ h),bit_inv,hb,he]

theorem action_zero (hw : w ∈ series G 1) (ha : p.a w = 0) (x : G) :
    bit 2 ⁅w,x⁆ = p.b w * p.A x := by
  have h := p.square_law hw x
  have k := p.square_law hw p.z
  rw [ha,mul_zero,zero_add,A_z,mul_one] at k
  rw [ha,mul_zero,zero_add,k] at h
  exact h.symm

theorem action (hw : w ∈ series G 1) (x : G) :
    bit 2 ⁅w,x⁆ = p.a w * p.B x + p.b w * p.A x := by
  have hz : p.z^2 ∈ series G 1 := pow_mem_series p.z 1
  by_cases h : ⁅p.t,w⁆ ∈ series G 5
  · have ha : p.a w = 0 := bit_zero.mpr h
    rw [ha,zero_mul,zero_add,p.action_zero hw ha]
  have ha : p.a w = 1 := bit_one.mpr h
  have ha' : p.a (p.z^2*w) = 0 := by rw [p.a_mul hz hw,a_z,ha,twice]
  have k := p.action_zero (mul_mem hz hw) ha' x
  rw [p.l₂.left x (br_mem hz _) (br_mem hw _),p.b_mul hz hw,b_sq,B_z,mul_zero,zero_add] at k
  rw [ha,one_mul,← k,B,← add_assoc,twice,zero_add]

theorem square (hw : w ∈ series G 1) : bit 3 (w^2) = p.b w * p.a w + p.b w := by
  have h := p.square_law hw p.z
  rw [A_z,mul_one] at h
  exact h

end
end Axes
end Gruppen2048.Flat
