module

public import Gruppen2048.QuarticFlatRealize

/-! Changing the lift outside the character kernel does not change
the group. The extra central coordinate corrects its square. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble

variable {n : ℕ} (a : Point n) (b : Vec 2)

def adjust (v : Vec n) : a.Kernel :=
  ⟨v,0,a.level v v + a.plane (a.p v) b,0⟩

def adjustInner (v : Vec n) (x : a.Kernel) : a.Kernel :=
  { x with z := x.z + (a.level x.x v + a.level v x.x) }

theorem adjust_mul (v : Vec n) (x y : a.Kernel) :
    a.adjustInner v (x*y) = a.adjustInner v x * a.adjustInner v y := by
  change a.adjustInner v (Kernel.product x y) = Kernel.product _ _
  apply Kernel.ext <;> simp only [adjustInner,Kernel.product,level_left,level_right]; abel

theorem adjust_inv (v : Vec n) (x : a.Kernel) :
    a.adjustInner v (a.adjustInner v x) = x := by
  simp [adjustInner,add_assoc,show ∀ x y : F, x+(y+(x+y)) = 0 by decide +kernel]

theorem adjust_turn (v : Vec n) (x : a.Kernel) :
    a.adjustInner v (a.auto (a.p v + b) x) * a.adjust b v =
      a.adjust b v * a.auto b (a.adjustInner v x) := by
  change Kernel.product (a.adjustInner v (a.turn _ x)) _ = Kernel.product _ (a.turn _ (a.adjustInner v x))
  have h0 (x) : a.plane x 0 = 0 := by simp [plane]
  have h1 (x) : a.plane 0 x = 0 := by simp [plane]
  apply Kernel.ext <;> simp only [Kernel.product,turn,adjust,adjustInner,polar,plane_left,plane_right,
    h0,h1,zero_add,add_zero]
  · exact add_comm _ _
  · ring_nf
    simp [show (2 : F) = 0 from by decide +kernel]
  · ring_nf
    simp [show (2 : F) = 0 from by decide +kernel]

theorem adjust_root (v : Vec n) :
    a.adjustInner v (a.root (a.p v + b)) =
      a.adjust b v * a.auto b (a.adjust b v) * a.root b := by
  change _ = Kernel.product (Kernel.product _ (a.turn _ _)) _
  have h0 (x) : a.plane x 0 = 0 := by simp [plane]
  have h1 (x) : a.plane 0 x = 0 := by simp [plane]
  have h2 (x) : a.level x 0 = 0 := by simp [level,bil]
  have h3 (x) : a.level 0 x = 0 := by simp [level,bil]
  apply Kernel.ext <;> simp only [Kernel.product,turn,root,adjustInner,adjust,polar,twice,
    map_zero,h0,h1,h2,h3,zero_add,add_zero]
  all_goals ring_nf; simp [show (2 : F) = 0 from by decide +kernel]
  exact Or.inr (by decide +kernel)

noncomputable def adjustIso (v : Vec n) : a.GroupOf (a.p v + b) ≃* a.GroupOf b where
  toFun x := ⟨if x.snd then a.adjustInner v x.fst * a.adjust b v else a.adjustInner v x.fst,x.snd⟩
  invFun x := ⟨a.adjustInner v (if x.snd then x.fst * (a.adjust b v)⁻¹ else x.fst),x.snd⟩
  left_inv := by
    rintro ⟨x,_|_⟩ <;> simp [adjust_inv]
  right_inv := by
    rintro ⟨x,_|_⟩ <;> simp [adjust_inv]
  map_mul' := by
    rintro ⟨x,_|_⟩ ⟨y,_|_⟩ <;>
      simp only [mk_ff,mk_ft,mk_tf,mk_tt,Bool.false_eq_true,ite_false,ite_true,
        adjust_mul,map_mul,adjust_root,mul_assoc]
    · rw [adjust_turn]
    · rw [← mul_assoc (a.adjustInner v (a.auto _ y)) (a.adjust b v),adjust_turn]
      simp only [mul_assoc]

theorem choice_iso {c : Vec 2} (hb : a.Spans b) (hc : a.Spans c) :
    Nonempty (a.GroupOf c ≃* a.GroupOf b) := by
  obtain ⟨x,hx|hx⟩ := hb c
  · obtain ⟨y,hy|hy⟩ := hc b
    · have he : c = a.p (x+y) + b := by rw [map_add,← hx,← hy,add_assoc,twice,add_zero]
      rw [he]
      exact ⟨a.adjustIso b _⟩
    · rw [hy]
      exact ⟨(a.adjustIso c y).symm⟩
  · rw [hx]
    exact ⟨a.adjustIso b _⟩

end Gruppen2048.Binary.Fourth.Flat.Point
