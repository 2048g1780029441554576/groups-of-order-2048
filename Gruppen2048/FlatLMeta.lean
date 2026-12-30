module
public import Gruppen2048.FlatLCert

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


open Binary Chain PC
open scoped commutatorElement
variable {i l : I} {d : ℕ} {G : Type} [Group G]

theorem w_four (i : I) : (w : K i)^4 = v := (core_signs i).1

theorem signs (j : K i →* G) :
    (j z ^ 2)^2 = selectV (j v) (i.val.testBit 3) ∧
    ⁅j r,j w⁆ = selectV (j v) (i.val.testBit 0) ∧
    ⁅j r,j z⁆⁻¹ * j r = (j w)^powerW i * (j r)^powerR i := by
  obtain ⟨_,hz,hw,hr⟩ := core_signs i
  simp only [← map_commutatorElement,← map_pow,← map_inv,← map_mul,hz,hw,hr]
  simp [selectV,apply_ite j]

theorem index_of (j : K i →* G) (hj : Function.Injective j)
    (hz : (j z ^ 2)^2 = selectV (j v) (l.val.testBit 3))
    (hw : ⁅j r,j w⁆ = selectV (j v) (l.val.testBit 0))
    (hr : ⁅j r,j z⁆⁻¹ * j r = (j w)^powerW l * (j r)^powerR l) : i = l := by
  obtain ⟨h₁,h₂,h₃⟩ := signs j
  apply valid_indices i l w r rfl rfl
  · apply hj
    simpa [selectV,apply_ite j] using h₂.symm.trans hw
  · apply hj
    simpa [selectV,apply_ite j] using h₁.symm.trans hz
  · apply hj
    simpa only [map_mul,map_pow] using h₃.symm.trans hr

theorem alter_mul (k l : K i) (e : Bool) : k * alter l e = alter (k*l) e := by
  cases e <;> simp [alter,mul_assoc]
theorem alter_add (k : K i) (e f : Bool) : alter (alter k e) f = alter k (e ^^ f) := by
  cases e <;> cases f <;> simp [alter,mul_assoc,(v_prop i).2]
theorem alter_inj (k : K i) : Function.Injective (alter k) := by
  intro e f
  cases e <;> cases f <;> simp [alter,(v_prop i).1]


theorem center (i : I) (x : K i) : x*w = w*x → x*z = z*x → x = 1 ∨ x = v := (validCenter i x).2

namespace Data
variable (a : Data d)

noncomputable abbrev j := a.fac.baseHom
theorem j_inj : Function.Injective a.j :=
  fun _ _ h => congrArg Factor.Model.a h

theorem lift_j (x : Vec d) (k : K a.i) :
    a.fac.lift x * a.j k = a.j (act (a.t x) k) * a.fac.lift x := a.fac.transport x k

def split : a.M ≃ K a.i × Vec d :=
  ⟨fun x => (x.a,x.v),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Finite a.M := Finite.of_injective _ a.split.injective

theorem decode (x : a.M) : a.j x.a * a.fac.lift x.v = x := a.fac.base_mul x.a x.v

theorem bracket (k : K a.i) (g : a.M) :
    ⁅a.j k,g⁆ = a.j (br k g.a (a.t g.v)) := by
  suffices hh : ⁅a.j k,a.j g.a*a.fac.lift g.v⁆ = a.j (br k g.a (a.t g.v)) by
    rwa [a.decode] at hh
  have he : a.fac.lift g.v * (a.j k)⁻¹ = (a.j (act (a.t g.v) k))⁻¹ * a.fac.lift g.v := by
    rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← a.lift_j,mul_inv_cancel_right]
  rw [commutatorElement_def,br,map_mul,map_mul,map_mul,map_inv,map_inv,
    mul_assoc (a.j k) _ (a.j k)⁻¹,mul_assoc (a.j g.a),he]
  group


variable (m : Move) (y : Vec d)

noncomputable def newZ : a.M := ⟨Z a.i m,y⟩

def col (x y : Vec d) : Bool := decide (Factor.level a.q x y ≠ 0)
abbrev qval (x : Vec d) := a.col x x

theorem fac_eq (x y : Vec d) : a.fac.f x y =
    alter (corr a.i (a.t x) (a.t y)) (a.col x y) := by
  change corr a.i (a.t x) (a.t y) * bitV a.i (Factor.level a.q x y) = _
  unfold col bitV alter
  split <;> simp_all

theorem prod (x y : a.M) :
    (x*y).a = x.a * act (a.t x.v) y.a * alter (corr a.i (a.t x.v) (a.t y.v)) (a.col x.v y.v) := by
  rw [Factor.Model.mul_a,a.fac_eq]; rfl

theorem new_sq (hy : a.t y = Y m) : (a.newZ m y)^2 = a.j (A a.i m (a.qval y)) := by
  rw [sq]
  apply Factor.Model.ext
  · rw [a.prod]
    simp only [newZ,hy]
    rfl
  · exact Third.twice y

theorem left_j (a : Data d) (k : K a.i) (g : a.M) :
    (a.j k * g).a = k*g.a := by
  change k * (action a.i ∘ a.t) 0 g.a * a.fac.f 0 g.v = _
  rw [a.fac.left,mul_one,Function.comp_apply,a.ht.zero]
  exact congrArg (k * ·) (neutral _ _).2

theorem right_j (a : Data d) (k : K a.i) (g : a.M) :
    (g * a.j k).a = g.a * act (a.t g.v) k := by
  change g.a * (action a.i ∘ a.t) g.v k * a.fac.f g.v 0 = _
  rw [a.fac.right,mul_one]
  rfl

theorem sq (a : Data d) (g : a.M) :
    g*g = a.j (alter (g.a * act (a.t g.v) g.a * corr a.i (a.t g.v) (a.t g.v)) (a.qval g.v)) := by
  apply Factor.Model.ext
  · rw [a.prod,alter_mul]; rfl
  · exact Third.twice _

theorem q_zero (a : Data d) : a.qval 0 = false := by
  have hh := a.fac_eq 0 0
  rw [a.fac.left,a.ht.zero,(corr_one _ _).1] at hh
  exact alter_inj (1 : K a.i) hh.symm

end Data

end Gruppen2048.Flat.L
