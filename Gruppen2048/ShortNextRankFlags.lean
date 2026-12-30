module
public import Gruppen2048.ShortNextRankFull

/-! Die beiden Modultypen von P₃ bei zweidimensionalem P₃/P₄
und eindimensionalem P₄. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextRank
open Ext LastPair ThirdSingle Chain

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
variable {xs cs : List Q} {μ ν : A →+ ZMod 2}

/-- Die einzige von null verschiedene Restklasse ist fest. -/
theorem fixed_line (I : Inv φ μ) (J : Inv φ ν)
    (hu : ∀ a b : A, μ a = 0 → ν a = 0 → μ b = 0 → ν b = 0 → a ≠ 0 → b ≠ 0 → a = b)
    (z : A) (hz : μ z = 0) (hz' : ν z = 0) (x : Q) : φ x z = z := by
  by_cases h : z = 0
  · rw [h,map_zero]
  · exact hu _ _ ((I x z).trans hz) ((J x z).trans hz') hz hz'
      (fun he => h ((φ x).injective (he.trans (map_zero (φ x)).symm))) h

section
variable {ρ : Q →* AddAut K}

theorem cyclic_flags (I : Inv ρ (fun3 0)) (J : Inv ρ (fun3 1)) :
    Flags ρ (fun3 0) (fun3 1) := by
  refine ⟨?_,I,J,?_,?_⟩
  · decide +kernel
  · intro z hz hz'
    refine ⟨?_,fixed_line I J (by decide +kernel) z hz hz'⟩
    revert z
    decide +kernel
  · intro z hz hz'
    left
    revert z
    decide +kernel

theorem cyclic_iff (B : Base xs cs) (h : Switched ρ) (f : cocycles ρ) :
    Exact f ↔ Independent f xs cs (fun3 0) (fun3 1) := by
  have inv (i : Fin 3) : Inv ρ (fun3 i) := by
    intro x a
    obtain ⟨g,hg⟩ := h x
    rw [hg,fun3_act]
  exact exact_iff B (cyclic_flags (inv 0) (inv 1)) f
end

abbrev Elementary := ZMod 2 × ZMod 2 × ZMod 2
def left : Elementary →+ ZMod 2 := AddMonoidHom.fst _ _
def right : Elementary →+ ZMod 2 :=
  (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)

section
variable {ρ : Q →* AddAut Elementary}

theorem elementary_flags (I : Inv ρ left) (J : Inv ρ right)
    (hm : ∃ x a, ρ x a ≠ a) : Flags ρ left right := by
  have hu : ∀ a b : Elementary, left a = 0 → right a = 0 →
      left b = 0 → right b = 0 → a ≠ 0 → b ≠ 0 → a = b := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩ hx hy ha hb h k
    change x = 0 at hx
    change y = 0 at hy
    change a = 0 at ha
    change b = 0 at hb
    subst x y a b
    have hz : z ≠ 0 := by intro e; subst z; exact h rfl
    have hc : c ≠ 0 := by intro e; subst c; exact k rfl
    rw [zcase z hz,zcase c hc]
  refine ⟨?_,I,J,?_,?_⟩
  · decide +kernel
  · intro z hz hz'
    refine ⟨?_,fixed_line I J hu z hz hz'⟩
    revert z
    decide +kernel
  · intro z hz hz'
    by_cases h : z = 0
    · exact .inl ⟨0,by rw [h,add_zero]⟩
    obtain ⟨x,a,ha⟩ := hm
    refine .inr ⟨x,a,hu _ _ hz hz' ?_ ?_ h (sub_ne_zero.mpr ha)⟩
    · rw [map_sub,I x a,sub_self]
    · rw [map_sub,J x a,sub_self]

theorem elementary_iff (B : Base xs cs) (I : Inv ρ left) (J : Inv ρ right)
    (hm : ∃ x a, ρ x a ≠ a) (f : cocycles ρ) :
    series (Ext f) 3 = (proj f).ker ↔ Independent f xs cs left right :=
  exact_iff B (elementary_flags I J hm) f
end

#print axioms cyclic_flags
#print axioms cyclic_iff
#print axioms elementary_flags
#print axioms elementary_iff
#print axioms layers
#print axioms passes
end Gruppen2048.Fifth.ShortNextRank
