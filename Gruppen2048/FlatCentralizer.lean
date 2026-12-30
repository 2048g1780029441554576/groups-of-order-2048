module

public import Gruppen2048.FlatImage

/-! Konjugationen modulo inneren Automorphismen aus Φ.
Der Kern ist der Raum der Nebenklassen mit einem Lift in C_G(N). -/

@[expose] public section

namespace Gruppen2048.Flat.Frame

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] [Finite G] {d n : ℕ} (p : Frame G n) (c : Chart p.core d)

omit [Finite G] in
theorem A_zero {x : G} (hx : x ∈ series G 1) : p.toAxes.A x = 0 :=
  bit_zero.mpr (br_first p.hu hx)

theorem A_core {x : G} (hx : x ∈ p.core) : p.toAxes.A x = 0 ↔ x ∈ series G 1 := by
  refine ⟨fun h => ?_,p.A_zero⟩
  rcases p.cosets hx with he|he
  · have hh := p.A_zero he
    rw [p.toAxes.A_mul,h,p.toAxes.A_z,zero_add] at hh
    exact (one_ne_zero hh).elim
  exact he

def silent : Subgroup G := series G 1 ⊔ Subgroup.centralizer (p.core : Set G)

theorem phi_factor (hs : ∀ x, p.toAxes.A (c.s x) = 0) (x y : Vec d) :
    (c.f x y).val ∈ series G 1 := by
  apply (p.A_core (c.f x y).property).mp
  have hh := p.toAxes.A_mul (c.s (x+y)) (c.s (x+y))⁻¹
  rw [mul_inv_cancel,p.A_zero (one_mem _),hs,zero_add] at hh
  simp only [Chart.f,p.toAxes.A_mul,hs,← hh,zero_add]

theorem silent_add (hs : ∀ x, p.toAxes.A (c.s x) = 0) (x y : Vec d) :
    c.s (x+y) ∈ p.silent ↔ c.s x * c.s y ∈ p.silent := by
  have hh : (c.f x y).val ∈ p.silent := (le_sup_left : series G 1 ≤ p.silent) (p.phi_factor c hs x y)
  rw [← p.silent.mul_mem_cancel_left hh]
  simp [Chart.f]

def nullSpace (hs : ∀ x, p.toAxes.A (c.s x) = 0) : Submodule F (Vec d) where
  carrier := {x | c.s x ∈ p.silent}
  zero_mem' := by change c.s 0 ∈ p.silent; rw [c.zero]; exact one_mem _
  add_mem' {x y} hx hy := (p.silent_add c hs x y).mpr (mul_mem hx hy)
  smul_mem' a x hx := by
    rcases casesF a with rfl|rfl
    · change c.s _ ∈ p.silent; rw [zero_smul,c.zero]; exact one_mem _
    · rw [one_smul]; exact hx

omit [Finite G] in
theorem same {g k : G} :
    g*k⁻¹ ∈ Subgroup.centralizer (p.core : Set G) ↔
      (MulAut.conjNormal g : MulAut p.core) = MulAut.conjNormal k := by
  constructor
  · intro h
    ext x
    have hu := (p.normal).conj_mem _ x.property k
    have hh := Subgroup.mem_centralizer_iff.mp h _ hu
    change g*x.val*g⁻¹ = k*x.val*k⁻¹
    calc g*x.val*g⁻¹ = (g*k⁻¹)*(k*x.val*k⁻¹)*(g*k⁻¹)⁻¹ := by group
         _ = _ := by rw [← hh,mul_inv_cancel_right]
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have hu := p.normal.conj_mem _ hx k⁻¹
    have he := congrArg Subtype.val (DFunLike.congr_fun h ⟨_,hu⟩)
    change g*(k⁻¹*x*(k⁻¹)⁻¹)*g⁻¹ = k*(k⁻¹*x*(k⁻¹)⁻¹)*k⁻¹ at he
    calc x * (g*k⁻¹) = (k*(k⁻¹*x*(k⁻¹)⁻¹)*k⁻¹)*(g*k⁻¹) := by group
         _ = _ := by rw [← he]; group

omit [Finite G] in
theorem same_lift (x y : Vec d) :
    c.s x * (c.s y)⁻¹ ∈ p.silent ↔
    ∃ a : p.core, a.val ∈ series G 1 ∧ MulAut.conj a * c.action x = c.action y := by
  have he (a : p.core) :
      a.val * c.s x * (c.s y)⁻¹ ∈ Subgroup.centralizer (p.core : Set G) ↔
      MulAut.conj a * c.action x = c.action y := by
    have ha : (MulAut.conjNormal a.val : MulAut p.core) = MulAut.conj a := by ext t; rfl
    rw [p.same,map_mul,ha]
    rfl
  constructor
  · intro h
    obtain ⟨a,ha,z,hz,haz⟩ := Subgroup.mem_sup_of_normal_left.mp h
    refine ⟨⟨a⁻¹,p.core_le (inv_mem ha)⟩,inv_mem ha,(he _).mp ?_⟩
    change a⁻¹ * c.s x * (c.s y)⁻¹ ∈ _
    rw [mul_assoc,← haz,inv_mul_cancel_left]
    exact hz
  · rintro ⟨a,ha,hh⟩
    exact Subgroup.mem_sup_of_normal_left.mpr
      ⟨_,inv_mem ha,_,(he a).mpr hh,by simp [mul_assoc]⟩

theorem outer_iff (hs : ∀ x, p.toAxes.A (c.s x) = 0) (x y : Vec d) :
    x+y ∈ p.nullSpace c hs ↔
    ∃ a : p.core, a.val ∈ series G 1 ∧ MulAut.conj a * c.action x = c.action y := by
  change c.s (x+y) ∈ p.silent ↔ _
  have hh : c.s y ^ 2 ∈ p.silent := (le_sup_left : series G 1 ≤ p.silent) (Binary.sq_mem _)
  rw [p.silent_add c hs,← p.same_lift c,← p.silent.mul_mem_cancel_right hh
    (y := c.s x * (c.s y)⁻¹)]
  simp [sq,mul_assoc]

end Gruppen2048.Flat.Frame
