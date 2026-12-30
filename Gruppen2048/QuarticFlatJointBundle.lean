module

public import Gruppen2048.QuarticFlatJointFrame

/-! A choice of coordinates for the lower rows, the radical and the compatible marks. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}

abbrev Coordinates (e r k : ℕ) := Vec e ≃ₗ[F] (Vec r × Vec k)

structure Bundle (d r k : ℕ) where
  C : Covec d
  nz : C ≠ 0
  X : Floor d r
  below : X.val ≤ LinearMap.range (Pairing.pureLinear C)
  Q : Rows d k
  free : Free X Q
  M : Marks d k
  law : partialLaw C (expand (markArray M Q))
  q : Coeffs r
  regular : Function.Injective (Base.Many.polar q)

variable {b : Bundle d r k} {U : Coordinates e r k}

structure Presents (p : Data a) (b : Bundle d r k) (U : Coordinates e r k) : Prop where
  char : a.C = b.C
  rows : ∀ v, U (quad a.S v) = (read (axisRows b.X) v,read b.Q v)
  square : ∀ w, Scalar.value p.q w = Scalar.value b.q (U w).1 + (b.M (U w).2).2
  mark : ∀ v, a.C v = 0 → ∀ w, Base.Many.polar p.q w = 0 → p.n v w = (b.M (U w).2).1 v

theorem Bundle.zero_axis (b : Bundle d r k) {v} (h : b.C v = 0) : read (axisRows b.X) v = 0 := by
  funext i
  have he : axisRows b.X (unit i) ∈ b.X.val := by rw [← axis_range b.X]; exact LinearMap.mem_range_self _ _
  obtain ⟨l,hl⟩ := b.below he
  change Scalar.value (axisRows b.X (unit i)) v = 0
  rw [← hl,Scalar.pure,h,zero_mul]

theorem polar_split {q : Coeffs e} {q' : Coeffs r} {M : Marks d k}
    (h : ∀ w, Scalar.value q w = Scalar.value q' (U w).1 + (M (U w).2).2)
    (w z) : Base.Many.polar q w z = Base.Many.polar q' (U w).1 (U z).1 := by
  have hh := h (w+z)
  rw [Base.Many.diag_add,h w,h z,map_add,Prod.fst_add,Prod.snd_add,map_add,Prod.snd_add,Base.Many.diag_add] at hh
  linear_combination hh

theorem radical_iff {q : Coeffs e} {q' : Coeffs r} {M : Marks d k}
    (h : ∀ w, Scalar.value q w = Scalar.value q' (U w).1 + (M (U w).2).2)
    (hi : Function.Injective (Base.Many.polar q')) (w) : Base.Many.polar q w = 0 ↔ (U w).1 = 0 := by
  constructor
  · intro hw
    apply hi
    rw [map_zero]
    apply LinearMap.ext
    intro v
    obtain ⟨z,hz⟩ := U.surjective (v,0)
    have he := polar_split h w z
    rw [hw,hz] at he
    exact he.symm
  intro hw
  apply LinearMap.ext
  intro v
  rw [polar_split h,hw,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]

theorem Presents.kernel (h : Presents p b U) (w) :
    Base.Many.polar p.q w = 0 ↔ (U w).1 = 0 := radical_iff h.square b.regular w

theorem Presents.bit_eq (h : Presents p b U) {w} (hw : Base.Many.polar p.q w = 0) :
    bit p.q w = (b.M (U w).2).2 := by
  rw [bit_rad _ hw,h.square,(h.kernel w).mp hw,Base.Many.diag_zero,zero_add]

theorem split_exists (b : Bundle d r k) (U : Coordinates e r k) :
    ∃ q, ∀ w, Scalar.value q w = Scalar.value b.q (U w).1 + (b.M (U w).2).2 := by
  let f (x y : Vec e) := Scalar.form b.q (U x).1 (U y).1 +
    (b.M (U x).2).2 * (b.M (U y).2).2
  have hf : Normal f := by
    apply normal_bil
    · intro x y z
      simp only [f,map_add,Prod.fst_add,Prod.snd_add,Scalar.left,add_mul]
      abel
    intro x y z
    simp only [f,map_add,Prod.fst_add,Prod.snd_add,Scalar.right,mul_add]
    abel
  obtain ⟨q,hq⟩ := Scalar.represent hf
  refine ⟨q,fun x => ?_⟩
  rw [← hq]
  dsimp only [f]
  rw [Base.Single.scalar_square]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Joint
