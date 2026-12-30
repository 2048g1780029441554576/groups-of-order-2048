module

public import Gruppen2048.QuarticFlatPairing
public import Gruppen2048.CubicSplit
public import Gruppen2048.CubicQuadratic

/-! Scalar cocycles for the two central coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

variable {n : ℕ}

structure Normal (c : Vec n → Vec n → F) : Prop where
  left : ∀ x, c 0 x = 0
  right : ∀ x, c x 0 = 0
  assoc : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)

theorem normal_bil {c : Vec n → Vec n → F}
    (hl : ∀ x y z, c (x+y) z = c x z + c y z)
    (hr : ∀ x y z, c x (y+z) = c x y + c x z) : Normal c := by
  constructor
  · intro x
    simpa only [zero_add,tensor_add_self] using hl 0 0 x
  · intro x
    simpa only [zero_add,tensor_add_self] using hr x 0 0
  · intro x y z
    rw [hl,hr]; abel

theorem Normal.pull {c : Vec n → Vec n → F} (hc : Normal c)
    (g : BasisChange n) : Normal (fun x y => c (g x) (g y)) := by
  exact ⟨fun x => by rw [map_zero,hc.left],fun x => by rw [map_zero,hc.right],
    fun x y z => by rw [map_add,map_add,hc.assoc]⟩

theorem Point.plane_normal (a : Point n) : Normal a.plane := normal_bil a.plane_left a.plane_right

theorem Point.level_normal (a : Point n) : Normal a.level := normal_bil a.level_left a.level_right

theorem Normal.split {f c : Vec n → Vec n → F} (hf : Normal f) (hc : Normal c)
    (hd : ∀ x, f x x = c x x) :
    ∃ k : Vec n → F, k 0 = 0 ∧ ∀ x y, f x y + k (x+y) = k x + k y + c x y := by
  let p : Cochain n 1 := fun x y => fromField (f x y - c x y)
  have hl (x) : p 0 x = 0 := by simp [p,hf.left,hc.left]
  have hr (x) : p x 0 = 0 := by simp [p,hf.right,hc.right]
  have ha (x y z) : p x y + p (x+y) z = p y z + p x (y+z) := by
    simp only [p,← map_add,sub_add_sub_comm,hf.assoc,hc.assoc]
  obtain ⟨l,h0,he⟩ := split_diagonal p hl hr ha (fun x => by simp [p,hd])
  refine ⟨fun x => toField (l x),by simp [h0],fun x y => ?_⟩
  have h := congrArg toField (he x y)
  simp only [p,map_add,toField_from] at h
  rw [← h]
  abel

theorem Normal.quad {f : Vec n → Vec n → F} (hf : Normal f) :
    ∃ q : AllMaps n 1, ∀ x, f x x = toField (q.val x) := by
  let p : Cochain n 1 := fun x y => fromField (f x y)
  have hl (x) : p 0 x = 0 := by simp [p,hf.left]
  have ha (x y z) : p x y + p (x+y) z = p y z + p x (y+z) := by
    simp only [p,← map_add,hf.assoc]
  have hq : QuadLaw (fun x => p x x) := by
    refine ⟨hl 0,fun x y z => ?_⟩
    change pol (fun x => p x x) (x+y) z = pol (fun x => p x x) x z + pol (fun x => p x x) y z
    rw [pol_pair p ha hl,pol_pair p ha hl,pol_pair p ha hl,pairPolar_add_left p ha]
  exact ⟨⟨_,hq⟩,fun x => rfl⟩

end Gruppen2048.Binary.Fourth.Flat
