module

public import Gruppen2048.ChainRealize
public import Gruppen2048.CubicCriterion

/-! # Zu verträglichen Marken gibt es ein abgeschlossenes flaches Datum -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k : ℕ}

/-- Der quadratische Teil von mid im Kozykel. -/
def square (M : Vec d → Vec d → F2) (u v w : Vec d) : F2 := M u w * M v w + M u v * M u w

def rim (c : Vec d → Vec d → F2) (u v w : Vec d) : F2 := c u v + c (u+v) w + c u (v+w) + c v w

/-- Eine trilineare Funktion. -/
structure Tri (f : Vec d → Vec d → Vec d → F2) : Prop where
  left : ∀ x x' y z, f (x+x') y z = f x y z + f x' y z
  mid : ∀ x y y' z, f x (y+y') z = f x y z + f x y' z
  right : ∀ x y z z', f x y (z+z') = f x y z + f x y z'

theorem Tri.add {f g : Vec d → Vec d → Vec d → F2} (hf : Tri f) (hg : Tri g) :
    Tri (fun u v w => f u v w + g u v w) where
  left x x' y z := by rw [hf.left,hg.left]; ring
  mid x y y' z := by rw [hf.mid,hg.mid]; ring
  right x y z z' := by rw [hf.right,hg.right]; ring

/-- Trilineare Funktionen mit verschwindender Symmetrisierung sind Ränder. -/
theorem tri_boundary {f : Vec d → Vec d → Vec d → F2} (hf : Tri f)
    (h : ∀ x y, f x x y + f x y x + f y x x = 0) :
    ∃ c, ∀ u v w, rim c u v w = f u v w := by
  let f' : Binary.Third.Cubic d 1 := fun u v w _ => f u v w
  have ht : Binary.Third.IsTri f' := ⟨fun x x' y z => funext fun _ => hf.left x x' y z,
    fun x y y' z => funext fun _ => hf.mid x y y' z,fun x y z z' => funext fun _ => hf.right x y z z'⟩
  obtain ⟨c,hc⟩ := (Binary.Third.boundary_iff_obstruction ht).mpr (fun x y => funext fun _ => h x y)
  exact ⟨fun u v => c u v 0,fun u v w => congrFun (congrFun (congrFun (congrFun hc u) v) w) 0⟩

/-- Bis auf Ränder ist der quadratische Teil trilinear. -/
theorem square_tri (M : Vec d →+ Vec d →+ F2) :
    ∃ (f : Vec d → Vec d → Vec d → F2) (c : Vec d → Vec d → F2), Tri f ∧
      ∀ u v w, square (fun a b => M a b) u v w = f u v w + rim c u v w := by
  let P : (Vec d → Vec d → F2) → Prop := fun M => (∃ N : Vec d →+ Vec d →+ F2, ∀ u v, M u v = N u v) ∧
    ∃ (f : Vec d → Vec d → Vec d → F2) (c : Vec d → Vec d → F2), Tri f ∧
      ∀ u v w, square M u v w = f u v w + rim c u v w
  have zero : P (fun _ _ => 0) := ⟨⟨0,fun _ _ => rfl⟩,fun _ _ _ => 0,fun _ _ => 0,
    ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,fun u v w => by simp [square,rim]⟩
  have add : ∀ M N, P M → P N → P (fun u v => M u v + N u v) := by
    rintro M N ⟨⟨m,hm⟩,f,c,hf,hc⟩ ⟨⟨n,hn⟩,f',c',hf',hc'⟩
    refine ⟨⟨m+n,fun u v => by change M u v + N u v = _; rw [hm,hn]; rfl⟩,_,fun u v => c u v + c' u v + M u v * N u v,hf.add hf',fun u v w => ?_⟩
    have h1 := hc u v w
    have h2 := hc' u v w
    simp only [square,rim,hm,hn,map_add,AddMonoidHom.add_apply] at h1 h2 ⊢
    linear_combination h1 + h2 - (m u v * n u v + m u w * n u w + m v w * n v w) * two_eq
  have atom : ∀ (a b : Vec d →+ F2), P (fun u v => a u * b v) := by
    intro a b
    refine ⟨⟨tens a b,fun _ _ => rfl⟩,fun u v w => a u * a v * b w + a u * b v * b w,fun _ _ => 0,
      ⟨fun x x' y z => ?_,fun x y y' z => ?_,fun x y z z' => ?_⟩,fun u v w => ?_⟩
    · simp only [map_add]; ring
    · simp only [map_add]; ring
    · simp only [map_add]; ring
    · have sqr : ∀ y : F2, y * y = y := by decide
      simp only [square,rim]
      linear_combination a u * a v * sqr (b w) + b v * b w * sqr (a u)
  have hsum : ∀ (s : Finset (Fin d)) (g : Fin d → Vec d → Vec d → F2), (∀ i, P (g i)) →
      P (fun u v => ∑ i ∈ s, g i u v) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add _ _ (hg i) ih
  have hM : (fun u v => M u v) = fun u v => ∑ i, u i * M (Pi.single i 1) v := by
    funext u v
    let e : Vec d →+ F2 := AddMonoidHom.mk' (fun u => M u v) (fun a b => by rw [map_add]; rfl)
    change e u = _
    conv_lhs => rw [show u = ∑ i, u i • (Pi.single i 1 : Vec d) by
      funext i; simp [Finset.sum_apply,Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change M (u i • Pi.single i 1) v = _
    rcases dich (u i) with h | h
    · rw [h,zero_smul,map_zero,zero_mul]; rfl
    · rw [h,one_smul,one_mul]
  have := hsum Finset.univ (fun i u v => u i * M (Pi.single i 1) v) (fun i =>
    atom (AddMonoidHom.mk' (fun u => u i) (fun _ _ => rfl)) (M (Pi.single i 1)))
  rw [← hM] at this
  exact this.2

/-- Daten mit erfüllter Symmetrisierung besitzen eine oberste Schicht. -/
theorem exists_top (D : Datum (Vec d) (Vec k)) (h : ∀ x v,
    D.sign x * D.mid v v + (1 + D.sign v) * (D.mid x v + D.mid v x)
      + D.tau x * ((D.root v + D.sign v) * D.root v)
      + D.tau v * ((D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x)
      + D.act x (D.form v v) + D.act v (D.form x v + D.form v x) = 0) :
    ∃ T, (D.retop T).Closed := by
  obtain ⟨f,c,hf,hc⟩ := square_tri D.mid
  let g : Vec d → Vec d → Vec d → F2 := fun u v w => D.sign u * D.mid v w
    + D.tau u * ((D.root v + D.sign v) * D.root w) + D.act u (D.form v w)
  have hg : Tri g := ⟨fun x y z w => by simp only [g,map_add,AddMonoidHom.add_apply]; ring,
    fun x y z w => by simp only [g,map_add,AddMonoidHom.add_apply]; ring,
    fun x y z w => by simp only [g,map_add]; ring⟩
  let R : Vec d → Vec d → Vec d → F2 := fun u v w => D.sign u * D.mid v w + D.mid u w * D.mid v w + D.mid u v * D.mid u w
      + D.tau u * ((D.root v + D.sign v) * D.root w) + D.act u (D.form v w)
  have hR : ∀ u v w, R u v w = f u v w + g u v w + rim c u v w := by
    intro u v w
    have := hc u v w
    simp only [square] at this
    simp only [R,g]; linear_combination this
  have sqr : ∀ y : F2, y * y = y := by decide
  -- der Rand trägt zur Symmetrisierung nur Randwerte bei
  have hb : ∀ x y, rim c x x y + rim c x y x + rim c y x x = c 0 y + c y 0 := by
    intro x y
    simp only [rim,vec_twice,add_comm y x]
    linear_combination (c x x + c (x+y) x + c x (x+y) + c x y + c y x) * two_eq
  have f0 : ∀ y, f 0 0 y = 0 ∧ f 0 y 0 = 0 ∧ f y 0 0 = 0 ∧ f 0 y y = 0 ∧ f y 0 y = 0 := by
    intro y
    have z : ∀ a b : Vec d, f 0 a b = 0 := fun a b => by
      have := hf.left 0 0 a b; rw [add_zero] at this; exact left_eq_add.mp this
    have z' : ∀ a b : Vec d, f a 0 b = 0 := fun a b => by
      have := hf.mid a 0 0 b; rw [add_zero] at this; exact left_eq_add.mp this
    exact ⟨z _ _,z _ _,z' _ _,z _ _,z' _ _⟩
  have c0 : ∀ y, c 0 y = c 0 0 := by
    intro y
    have h1 := hc 0 0 y
    simp only [square,rim,map_zero,AddMonoidHom.zero_apply,mul_zero,(f0 y).1,zero_add,add_zero] at h1
    linear_combination h1 + (2 * c 0 y) * two_eq
  have c1 : ∀ y, c y 0 = c 0 0 := by
    intro y
    have h1 := hc y 0 0
    simp only [square,rim,map_zero,mul_zero,(f0 y).2.2.1,zero_add,add_zero] at h1
    linear_combination h1 + (2 * c y 0) * two_eq
  obtain ⟨e,he⟩ := tri_boundary (hf.add hg) (by
    intro x y
    have h1 := h y x
    have h2 := hb x y
    rw [c0 y,c1 y,CharTwo.add_self_eq_zero] at h2
    have e1 := hR x x y; have e2 := hR x y x; have e3 := hR y x x
    have h3 : R x x y + R x y x + R y x x = 0 := by
      rw [← h1]
      simp only [R,map_add]
      linear_combination sqr (D.mid x y) + sqr (D.mid y x) + (D.mid x x * D.mid x y + D.mid x x * D.mid y x) * two_eq
    linear_combination h3 - h2 - e1 - e2 - e3 + (0:F2) * two_eq)
  let t : Vec d → Vec d → F2 := fun u v => c u v + e u v
  have ht : ∀ u v w, rim t u v w = R u v w := by
    intro u v w
    rw [hR]
    have := he u v w
    simp only [rim,t] at this ⊢
    linear_combination this
  have t0 : ∀ y, t 0 y = t 0 0 := by
    intro y
    have h1 := ht 0 0 y
    simp only [R,rim,map_zero,AddMonoidHom.zero_apply,mul_zero,zero_mul,zero_add,add_zero] at h1
    linear_combination h1 - (t 0 y + t 0 0) * two_eq
  have t1 : ∀ y, t y 0 = t 0 0 := by
    intro y
    have h1 := ht y 0 0
    simp only [R,rim,map_zero,AddMonoidHom.zero_apply,mul_zero,zero_mul,zero_add,add_zero] at h1
    linear_combination h1 - (t y 0 + t 0 0) * two_eq
  refine ⟨fun u v => t u v + t 0 0,fun v => ?_,fun v => ?_,fun u v w => ?_⟩
  · change t 0 v + t 0 0 = 0
    rw [t0,CharTwo.add_self_eq_zero]
  · change t v 0 + t 0 0 = 0
    rw [t1,CharTwo.add_self_eq_zero]
  · change t u v + t 0 0 + (t (u+v) w + t 0 0) + (t v w + t 0 0) + (t u (v+w) + t 0 0) = R u v w
    rw [← ht]
    simp only [rim]
    linear_combination (2 * t 0 0) * two_eq

end Gruppen2048.Chain
