module

public import Gruppen2048.CubicDualCount

/-! Die Zeilen der mittleren Schicht als Teilraum aller quadratischen
Koeffizienten mit eindimensionalem Ziel. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

def middleMap (s : Family d e) :
    (Vec e →ₗ[F] Vec 1) →ₗ[F] (Pair d → Vec 1) where
  toFun U := fun p => U (coeff s p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem middle_diag (s : Family d e) (U : Vec e →ₗ[F] Vec 1) (x : Vec d) :
    diag (middleMap s U) x = U (quad s x) := by
  simp only [diag,bil,quad,cross,map_sum,map_smul]
  rfl

theorem middle_motion (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (U : Vec e →ₗ[F] Vec 1) :
    motionMap s S B (U,0) = middleMap s U := by
  apply diag_injective
  funext x
  rw [diag_motionMap, middle_diag]
  simp [motion]

def middleSpace (s : Family d e) : Submodule F (Pair d → Vec 1) :=
  LinearMap.range (middleMap s)

theorem middle_ker_iff (s : Family d e) (S : Vec e →ₗ[F] Vec 1)
    (B : ActionData d e 1) (y : Module.Dual F (Pair d → Vec 1)) :
    (∀ U, y (motionMap s S B (U,0)) = 0) ↔ middleSpace s ≤ LinearMap.ker y := by
  simp only [middle_motion]
  exact ⟨fun h _ ⟨U,hu⟩ => hu ▸ h U, fun h U => h (LinearMap.mem_range_self _ U)⟩

theorem middle_injective (s : Family d e) : Function.Injective (middleMap s) := by
  intro U V he
  have ht : AddSubgroup.closure (Set.range (quad s)) ≤ (U - V).toAddMonoidHom.ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x,rfl⟩
    change U (quad s x) - V (quad s x) = 0
    rw [← middle_diag,← middle_diag,he,sub_self]
  rw [quad_span] at ht
  exact LinearMap.ext fun x => sub_eq_zero.mp (ht (AddSubgroup.mem_top x))

end Gruppen2048.Binary.Third
