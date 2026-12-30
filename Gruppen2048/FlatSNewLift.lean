module
public import Gruppen2048.FlatSChange
public import Gruppen2048.FlatSTests

/-! Die neuen Schnitte und ihre Quadrate. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open Binary
variable {i : I} {d : ℕ}

theorem alter_mul (k l : K i) (e : Bool) : k * alter l e = alter (k*l) e := by
  cases e <;> simp [alter,mul_assoc]
theorem alter_add (k : K i) (e f : Bool) : alter (alter k e) f = alter k (e ^^ f) := by
  cases e <;> cases f <;> simp [alter,mul_assoc,(v_prop i).2]
theorem alter_inj (k : K i) : Function.Injective (alter k) := by
  intro e f
  cases e <;> cases f <;> simp [alter,(v_prop i).1]

namespace Data
variable {a : Data d} {m : Move} {y : Vec d}

theorem left_j (a : Data d) (k : K a.i) (g : a.M) :
    (a.j k * g).a = k*g.a := by
  change k * (action a.i ∘ a.t) 0 g.a * a.fac.f 0 g.v = _
  rw [a.fac.left,mul_one,Function.comp_apply,a.ht.zero]
  exact congrArg (k * ·) (neutral _ _)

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

namespace Swap
variable (b : Swap a m y (dest a.i m))

include b in
theorem enabled_at (x : Vec d) : enabled a.i m (a.t x) = true := by
  obtain ⟨j,hj⟩ := a.ht.plane
  rw [enabled,← b.hy]
  cases j <;> simp [hj]

theorem corrected (x : Vec d) {h : K a.i}
    (hh : localCheck a.i m (a.t x) (a.qval y) (a.col x y) (a.col y x) h) :
    let s : a.M := ⟨h,x⟩
    ; Runs b.c.map s (a.t x) ∧ s*s =
      b.c.map (alter (corr (dest a.i m) (a.t x) (a.t x)) (a.qval x ^^ sh a.i m (a.t x))) := by
  obtain ⟨ho,hw,hz,hq⟩ := hh
  obtain ⟨hw',hz',hc'⟩ := words_ok (dest a.i m) (a.t x)
  dsimp only
  constructor
  · apply runs_of
    · rw [mul_inv_eq_iff_eq_mul,b.c.map_w,b.hw,b.read _ hw']
      apply Factor.Model.ext
      · rw [a.left_j,a.right_j]
        exact hw
      · change x + 0 = 0 + x
        rw [add_zero,zero_add]
    · rw [mul_inv_eq_iff_eq_mul,← inv_mul_cancel_right (act (a.t x) (z : K (dest a.i m))) z,
        map_mul,b.read _ hz',b.c.map_z,b.hz,mul_assoc]
      apply Factor.Model.ext
      · rw [a.prod,a.left_j,a.prod]
        simp only [newZ,b.hy]
        exact hz
      · change x+y = 0+(y+x)
        rw [zero_add,add_comm]
  · rw [a.sq]
    simp only [hq,alter_add,Bool.xor_comm (sh a.i m (a.t x)) (a.qval x)]
    unfold alter
    split
    · rw [map_mul,map_mul,b.map_V,b.read _ hc']
    exact (b.read _ hc').symm

theorem choose_s (x : Vec d) : ∃ s : a.M, (x = 0 → s = 1) ∧ s.v = x ∧ oddZ s.a = false ∧
    Runs b.c.map s (a.t x) ∧ s*s =
      b.c.map (alter (corr (dest a.i m) (a.t x) (a.t x)) (a.qval x ^^ sh a.i m (a.t x))) := by
  by_cases hx : x = 0
  · subst x
    refine ⟨1,fun _ => rfl,rfl,o1 _,?_,?_⟩
    · intro k
      rw [a.ht.zero,neutral,one_mul,mul_one]
    rw [a.ht.zero,a.q_zero,(pair_ok a.i m).2.2.2.2.2.2,(corr_one _ _).1]
    simp [alter]
  have hc := checked a.i m (a.t x) (b.enabled_at x) (a.qval y) (a.col x y) (a.col y x)
  rcases hc with h|h
  · exact ⟨⟨_,x⟩,fun e => (hx e).elim,rfl,h.1,b.corrected x h⟩
  exact ⟨⟨_,x⟩,fun e => (hx e).elim,rfl,h.1,b.corrected x h⟩

end Swap
end Data
end Gruppen2048.Flat.S
