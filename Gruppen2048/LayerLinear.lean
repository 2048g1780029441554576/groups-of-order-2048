module

public import Gruppen2048.LayerVariation

/-! Die beiden linearen Operatoren des gemeinsamen Gleichungssystems.
X enthält g genau einmal. Auch die Scherungen a und b werden nicht
pro oberer Koordinate dupliziert. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ} {A : Datum d e h} (r : Next A k)

abbrev X (d e h k : ℕ) :=
  (Pair d → Vec h) × (Vec e →ₗ[F] Vec k) × ActionData d e k

abbrev Params (d e h k : ℕ) :=
  (Vec d →ₗ[F] Vec e) × (Vec e →ₗ[F] Vec h) × (Vec h →ₗ[F] Vec k)

def test (u : X d e h k) (x y : Vec d) : Vec k :=
  r.T (pol (diag u.1) x y) + (r.C x (pol (diag u.1) x y) + r.C y (diag u.1 x)) +
    (u.2.1 (cross A.s x y + cross A.s y x) +
      (u.2.2 x (cross A.s x y + cross A.s y x) + u.2.2 y (quad A.s x)))

def equations : X d e h k →ₗ[F] Cochain d k where
  toFun := test r
  map_add' u v := by
    funext x y
    simp only [test,Prod.fst_add,Prod.snd_add,pol_diag,bil,Pi.add_apply,smul_add,
      Finset.sum_add_distrib,diag_add,map_add,LinearMap.add_apply]
    abel
  map_smul' c u := by
    rcases scalar_cases c with rfl | rfl
    · simp only [zero_smul,RingHom.id_apply]
      funext x y
      simp [test,pol_diag,bil,diag_zero]
    · simp

theorem mem_equations (u : X d e h k) :
    u ∈ LinearMap.ker (equations r) ↔ Allows r u.1 u.2.1 u.2.2 := by
  rw [LinearMap.mem_ker,allows_iff]
  exact ⟨fun h x y => congrFun (congrFun h x) y,fun h => funext fun x => funext (h x)⟩

theorem fits_iff_kernel {g : Pair d → Vec h} (hg : Fits r g) (a : Pair d → Vec h) :
    Fits r (g+a) ↔ ∃ S B, (a,S,B) ∈ LinearMap.ker (equations r) := by
  rw [fits_shift_iff hg]
  exact exists_congr fun u => exists_congr fun v => (mem_equations r (a,u,v)).symm

def shearAction (p : Params d e h k) : ActionData d e k where
  toFun x := r.D (p.1 x) + (r.C x).comp p.2.1 + p.2.2.comp (A.B x)
  map_add' x y := by
    apply LinearMap.ext
    intro w
    simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply]
    abel
  map_smul' c x := by
    rcases scalar_cases c with rfl | rfl <;> simp

def shearColumn (p : Params d e h k) : X d e h k :=
  (motionMap A.s A.S A.B (p.2.1,p.1),
    r.T.comp p.2.1 + p.2.2.comp A.S,shearAction r p)

theorem action_eval (p : Params d e h k) (x : Vec d) (w : Vec e) :
    shearAction r p x w = r.D (p.1 x) w + r.C x (p.2.1 w) + p.2.2 (A.B x w) := rfl

def shearMatrix : Params d e h k →ₗ[F] X d e h k where
  toFun := shearColumn r
  map_add' u v := by
    apply Prod.ext
    · exact map_add (motionMap A.s A.S A.B) (u.2.1,u.1) (v.2.1,v.1)
    apply Prod.ext
    · apply LinearMap.ext
      intro w
      simp only [shearColumn,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,LinearMap.comp_apply,
        map_add]
      abel
    · apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro w
      simp only [shearColumn,Prod.fst_add,Prod.snd_add,action_eval,map_add,LinearMap.add_apply]
      abel
  map_smul' c p := by
    rcases scalar_cases c with rfl | rfl
    · simp only [zero_smul,RingHom.id_apply]
      have he : shearAction r 0 = 0 := by
        ext x w
        simp [action_eval]
      simp [shearColumn,he]
      exact map_zero _
    · simp

theorem symmetric (w v : Vec e) : r.D w v = r.D v w := by
  have he := r.laws.alt (w+v)
  rw [map_add r.D,LinearMap.add_apply,map_add,map_add,r.laws.alt,r.laws.alt,zero_add,add_zero] at he
  exact vec_eq_of_add_eq_zero he

theorem polar_second (x y : Vec d) (w : Vec e) :
    r.D (cross A.s x y + cross A.s y x) w =
      r.C x (A.B y w) + r.C y (A.B x w) := by
  have hh := r.laws.second (x+y) w
  rw [motion_quad_add,map_add r.D,map_add r.D,LinearMap.add_apply,LinearMap.add_apply,
    r.laws.second,r.laws.second,map_add A.B,LinearMap.add_apply,map_add r.T,
    map_add r.C,LinearMap.add_apply,map_add (r.C x),map_add (r.C y)] at hh
  exact add_left_cancel (hh.trans (by abel))

theorem shear_valid (p : Params d e h k) :
    shearMatrix r p ∈ LinearMap.ker (equations r) := by
  rw [mem_equations,allows_iff]
  intro x y
  change test r (shearColumn r p) x y = 0
  unfold test shearColumn
  dsimp only
  rw [diag_motionMap,motion_pol,action_eval,action_eval,symmetric r (p.1 x),symmetric r (p.1 y),polar_second r,
    r.laws.second,motion]
  have hc := congrArg p.2.2 (A.ok x y)
  rw [map_add p.2.2,map_add p.2.2,map_zero] at hc
  rw [map_add r.T,map_add r.T,map_add (r.C x),map_add (r.C x),map_add (r.C y),
    map_add (r.C y),r.laws.first,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  let q := cross A.s x y + cross A.s y x
  let m := r.T (p.2.1 q) + r.C x (p.2.1 q) + r.C y (p.2.1 (quad A.s x)) +
    r.T (A.B x (p.1 y)) + r.C x (A.B x (p.1 y)) +
    r.C x (A.B y (p.1 x)) + r.C y (A.B x (p.1 x))
  refine Eq.trans (b := m + m + (r.T (A.B y (p.1 x)) + r.T (A.B y (p.1 x))) +
    (p.2.2 (A.S q) + (p.2.2 (A.B x q) + p.2.2 (A.B y (quad A.s x))))) ?_ ?_
  · unfold m q
    abel
  · unfold q
    rw [twice,twice,hc,add_zero,add_zero]

theorem range_le_kernel : LinearMap.range (shearMatrix r) ≤ LinearMap.ker (equations r) := by
  rintro _ ⟨p,rfl⟩
  exact shear_valid r p

#print axioms fits_iff_kernel
#print axioms range_le_kernel

end Gruppen2048.Binary.Fourth.Layer
