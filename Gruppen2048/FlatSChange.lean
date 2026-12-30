module
public import Gruppen2048.FlatSCert

/-! Jeder der geprüften Wechsel ergibt einen neuen markierten Kern. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open scoped commutatorElement
open Binary Chain PC
variable {i l : I} {d : ℕ} {G : Type} [Group G]

theorem w_sq (i : I) : (w : K i)^2 = u := (raw i).2.2.2.1
theorem r_sq (i : I) : (r : K i)^2 = v := (raw i).2.2.2.2.1

def tau (x y : G) (b : Bool) := if b then x else x*y
def selectV (x : G) (b : Bool) := if b then x else 1

theorem signs (j : K i →* G) :
    (j z ^ 2)^2 = selectV (j v) (i.val.testBit 1) ∧
    ⁅j r,j z⁆ = tau ((j w)^2) (j v) (i.val.testBit 0) := by
  obtain ⟨_,_,_,hw,_,_,_,_,hz,hr⟩ := raw i
  rw [← map_pow,← map_pow,← map_pow,← map_commutatorElement,hw,hz,hr]
  simp [tau,selectV,apply_ite j]

theorem index_of (j : K i →* G) (hn : j v ≠ 1)
    (hz : (j z ^ 2)^2 = selectV (j v) (l.val.testBit 1))
    (hr : ⁅j r,j z⁆ = tau ((j w)^2) (j v) (l.val.testBit 0)) : i = l := by
  obtain ⟨h₁,h₂⟩ := signs j
  rw [hz] at h₁
  rw [hr] at h₂
  apply injI
  · generalize i.val.testBit 0 = a at *
    generalize l.val.testBit 0 = b at *
    cases a <;> cases b <;> simp [tau,hn] at *
  · generalize i.val.testBit 1 = a at *
    generalize l.val.testBit 1 = b at *
    cases a <;> cases b <;> simp [selectV,hn,Ne.symm hn] at *

namespace Data
variable (a : Data d) (m : Move) (y : Vec d)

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

variable {a m y} {p : Frame a.M 5}

structure Swap (a : Data d) (m : Move) (y : Vec d) (i : I) where
  p : Frame a.M 5
  c : Coord p i
  hw : p.w = a.j (W a.i m)
  hz : p.z = a.newZ m y
  hy : a.t y = Y m

namespace Swap
variable (b : Swap a m y i)

theorem map_R : b.c.map r = a.j (R a.i m) := by
  rw [b.c.map_r,Frame.r,b.hw,b.hz,a.bracket]
  simp only [newZ,b.hy,R]

theorem map_V : b.c.map v = a.j v := by
  rw [← r_sq i,map_pow,b.map_R,← map_pow,(pair_ok a.i m).2.2.2.1]

include b in
theorem index : i = dest a.i m := by
  obtain ⟨_,_,_,_,he,hf,_⟩ := pair_ok a.i m
  apply index_of b.c.map
  · rw [b.map_V,← map_one a.j]
    exact fun h => (v_prop a.i).1 (a.j_inj h)
  · rw [b.map_V,b.c.map_z,b.hz,a.new_sq m y b.hy,← map_pow,he]
    simp [selectV,apply_ite a.j]
  · rw [b.map_R,b.c.map_z,b.hz,b.c.map_w,b.hw,b.map_V,a.bracket]
    simp only [newZ,b.hy,hf,tau,apply_ite a.j,map_mul,map_pow]

end Swap

theorem swap (a : Data d) (m : Move) (y : Vec d) (hy : a.t y = Y m) :
    Nonempty (Swap a m y (dest a.i m)) := by
  obtain ⟨hw,hz,hc,_⟩ := pair_ok a.i m
  obtain ⟨p,hp,hq⟩ := a.frame hw (g := a.newZ m y) hz (by simp only [newZ,hy,hc])
  obtain ⟨i,⟨c⟩⟩ := coord p a.shape.plane_size
  let b : Swap a m y i := ⟨p,c,hp,hq,hy⟩
  exact b.index ▸ (show Nonempty (Swap a m y i) from ⟨b⟩)

namespace Swap
variable (b : Swap a m y (dest a.i m))

theorem read (k : K (dest a.i m)) (hk : oddZ k = false) :
    b.c.map k = a.j (readK a.i m (a.qval y) k) := by
  calc
    _ = b.c.map (w^(k.x.val%4)*r^(k.x.val/4%4)*(z^2)^(k.x.val/32)) :=
      congrArg b.c.map (words _ _ hk)
    _ = _ := by
      simp only [readK,map_mul,map_pow,b.c.map_w,b.hw,b.c.map_z,b.hz,b.map_R,
        a.new_sq m y b.hy]

end Swap
end Data
end Gruppen2048.Flat.S
