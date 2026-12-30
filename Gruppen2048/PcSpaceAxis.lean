module

public import Gruppen2048.PcSpaceTail
public import Gruppen2048.ProbeBits
public import Gruppen2048.PcSpaceExclusion

/-! Die drei Projektionen entlang der drei Geraden der ersten beiden
Koordinaten und die Projektion entlang der ganzen Ebene. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

inductive Axis where
  | first
  | second
  | both
  deriving DecidableEq, Repr

def Axis.code : Axis → ℕ
  | .first => 1
  | .second => 2
  | .both => 3

def Axis.point (s : Axis) (e : ℕ) := unpack (e+2) s.code

def dropTwo (e : ℕ) := (dropFirst e).comp (dropFirst (e+1))

theorem dropTwo_surjective (e : ℕ) : Function.Surjective (dropTwo e) :=
  (dropFirst_surjective e).comp (dropFirst_surjective (e+1))

theorem projection_rank {d e : ℕ} {π : Vec d →ₗ[F] Vec e} (hs : Function.Surjective π) :
    rankOf π.ker = d - e := by
  have he := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at he
  unfold rankOf
  omega

theorem dropTwo_rank (e : ℕ) : rankOf (dropTwo e).ker = 2 := by
  rw [projection_rank (dropTwo_surjective e)]
  omega

namespace Axis

def reduce : Axis → F → F → F
  | .first, _, y => y
  | .second, x, _ => x
  | .both, x, y => x+y

def project (s : Axis) (e : ℕ) : Vec (e+2) →ₗ[F] Vec (e+1) where
  toFun x := Fin.cons (s.reduce (x 0) (x (Fin.succ 0))) (dropTwo e x)
  map_add' x y := by
    funext j
    cases j using Fin.cases with
    | zero => cases s <;> simp [reduce,add_add_add_comm]
    | succ i => simp
  map_smul' c x := by
    funext j
    cases j using Fin.cases with
    | zero => cases s <;> simp [reduce,mul_add]
    | succ i => simp

theorem project_zero {e : ℕ} (s : Axis) (x : Vec (e+2)) :
    project s e x 0 = s.reduce (x 0) (x (Fin.succ 0)) := rfl

theorem project_succ {e : ℕ} (s : Axis) (x : Vec (e+2)) (i : Fin e) :
    project s e x i.succ = x i.succ.succ := by
  simp [project, dropTwo]

def sectionVec {e : ℕ} (s : Axis) (w : Vec (e+1)) : Vec (e+2) :=
  match s with
  | .first | .both => Fin.cons 0 w
  | .second => Fin.cons (w 0) (Fin.cons 0 (dropFirst e w))

theorem project_section (s : Axis) {e : ℕ} (w : Vec (e+1)) :
    project s e (s.sectionVec w) = w := by
  funext j
  cases j using Fin.cases with
  | zero => rw [project_zero]; cases s <;> simp [sectionVec,reduce]
  | succ i => rw [project_succ]; cases s <;> simp [sectionVec]

theorem project_surjective (s : Axis) (e : ℕ) : Function.Surjective (project s e) :=
  fun w => ⟨s.sectionVec w,s.project_section w⟩

theorem project_rank (s : Axis) (e : ℕ) : rankOf (project s e).ker = 1 := by
  rw [projection_rank (s.project_surjective e)]
  omega

theorem point_first (e : ℕ) : first.point e = unit 0 := unpack_pow (0 : Fin (e+2))

theorem point_second (e : ℕ) : second.point e = unit (Fin.succ 0) :=
  unpack_pow ((0 : Fin (e+1)).succ)

theorem point_both (e : ℕ) : both.point e = first.point e + second.point e :=
  unpack_xor (e+2) 1 2

theorem point_ne (s : Axis) (e : ℕ) : s.point e ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h (Fin.succ 0)
  cases s <;> simp [point_both,point_first,point_second,unit] at h₀ h₁

theorem point_mem (s : Axis) (e : ℕ) : s.point e ∈ (s.project e).ker := by
  rw [LinearMap.mem_ker]
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [project_zero]
    cases s <;> simp [reduce,point_both,point_first,point_second,unit]
    exact (by decide : (1:F)+1=0)
  | succ j =>
    rw [project_succ]
    have hz : (0 : Fin (e+2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
    have ho : (1 : Fin (e+2)) ≠ j.succ.succ := by
      change (0 : Fin (e+1)).succ ≠ j.succ.succ
      exact fun he => Fin.succ_ne_zero j (Fin.succ_injective _ he.symm)
    cases s <;> simp [point_both,point_first,point_second,unit,hz,ho]

end Axis

end Gruppen2048.Binary.Space
