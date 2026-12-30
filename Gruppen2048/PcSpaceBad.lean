module

public import Gruppen2048.PcSpaceCount

/-! Ein ausgeschlossener Unterraum vom Rang zwei. Ist ein Schnitt echt
und nichttrivial, enthält er über dem Zweierkörper genau eine Richtung. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d : ℕ}

def Preserves (ρ : A →* BasisChange d) (K : Plane d) : Prop :=
  ∀ (a : A) (v : Vec d), v ∈ K ↔ ρ a v ∈ K

def UniqueIntersection (K : Plane d) : Prop :=
  ∀ U : Plane d, ¬ K ≤ U → ∀ x ∈ K, x ∈ U → x ≠ 0 →
    ∀ y ∈ K, y ∈ U → y ≠ 0 → x = y

def properRank (k : ℕ) (K U : Plane d) : Prop := rankOf U = k ∧ ¬ K ≤ U

def meets (ρ : A →* BasisChange d) (f : Vec d) (U : Plane d) : Prop :=
  ∃ a : A, ρ a f ∈ U

def meetsAny (ρ : A →* BasisChange d) (xs : List (Vec d)) (U : Plane d) : Prop :=
  ∃ f ∈ xs, meets ρ f U

def pointGroup (ρ : A →* BasisChange d) (f : Vec d) : Subgroup A where
  carrier := {a | ρ a f = f}
  one_mem' := by change ρ 1 f = f; rw [map_one]; rfl
  mul_mem' {a b} ha hb := by
    change ρ a f = f at ha
    change ρ b f = f at hb
    change ρ (a*b) f = f
    rw [map_mul,mul_apply_eq_comp,hb,ha]
  inv_mem' {a} ha := by
    change ρ a f = f at ha
    change ρ a⁻¹ f = f
    apply (ρ a).injective
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,ha,map_one]
    rfl

abbrev onPoint (ρ : A →* BasisChange d) (f : Vec d) : pointGroup ρ f →* BasisChange d :=
  ρ.comp (pointGroup ρ f).subtype

theorem point_fixes (ρ : A →* BasisChange d) (f : Vec d) (a : pointGroup ρ f) :
    onPoint ρ f a f = f := a.property

end Gruppen2048.Binary.Space
