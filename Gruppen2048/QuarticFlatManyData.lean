module

public import Gruppen2048.QuarticFlatManyRadical

/-! The middle quadratic form and the radical commutator marks of an arbitrary scalar cocycle. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

noncomputable def retract (a : Base d e) := a.proj_exists.choose

theorem retract_mem (a : Base d e) (x) : a.C (retract a x) = 0 := a.proj_exists.choose_spec.1 x

theorem retract_id (a : Base d e) {x} (hx : a.C x = 0) : retract a x = x :=
  a.proj_exists.choose_spec.2 x hx

structure Data (a : Base d e) where
  q : Coeffs e
  n : Vec d →ₗ[F] Covec e
  active : polar q ≠ 0
  axis : ∀ x, a.C x = 0 → polar q (quad a.S x) = 0
  projected : ∀ x w, n (retract a x) (rad q w) = n x w
  fits : Fits a (bit q) n

structure Realizes (p : Data a) (j : a.Q → a.Q → F) : Prop where
  law : a.Law j
  square : ∀ w, a.middleSquare j w = Scalar.value p.q w
  mark : ∀ r, polar p.q r = 0 → ∀ x, a.c x = 0 → a.mix j r x = p.n x.2 r

theorem polar_middle (h : a.Law j) {q : Coeffs e}
    (hs : ∀ w, a.middleSquare j w = Scalar.value q w) : polar q = alternating h := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have he := pair_middleSquare h u v
  rw [hs,hs,hs,diag_add] at he
  exact add_left_cancel he

theorem cross_axis {q : Coeffs e} (ha : ∀ x, a.C x = 0 → polar q (quad a.S x) = 0)
    {x y} (hx : a.C x = 0) (hy : a.C y = 0) :
    polar q (cross a.S x y + cross a.S y x) = 0 := by
  have he := ha (x+y) (by rw [map_add,hx,hy,zero_add])
  rwa [motion_quad_add,map_add,map_add,ha _ hx,ha _ hy,zero_add,zero_add] at he

theorem Realizes.alt {p : Data a} (h : Realizes p j) : polar p.q = alternating h.law :=
  polar_middle h.law h.square

theorem Realizes.strong {p : Data a} (h : Realizes p j) : a.Strong j := by
  by_contra hn
  apply p.active
  rw [h.alt]
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  by_contra he
  exact hn ⟨_,a.first v,_,a.first w,fun eq => he (show a.pair j v w = 0 by
    rw [pair,skewBit,eq,tensor_add_self])⟩

theorem extract_marks (h : a.Law j) (q : Coeffs e) (he : polar q = alternating h) :
    ∃ n : Vec d →ₗ[F] Covec e, ∀ v w, n v w = a.mix j (rad q w) (0,retract a v) := by
  let f (v : Vec d) : Covec e := lineAdditive (fun w => a.mix j (rad q w) (0,retract a v))
    (fun u w => by rw [map_add,mix_add (x := (0,retract a v)) h _ _ (retract_mem a v)])
  have hadd (x y) : f (x+y) = f x + f y := by
    apply LinearMap.ext
    intro w
    have hh : alternating h (rad q w) = 0 := he ▸ rad_mem q w
    obtain ⟨l,hl⟩ := mark (r := rad q w) h (fun u => LinearMap.congr_fun hh u)
    have hf (v) : f v w = l (retract a v) := hl _ (retract_mem a v)
    rw [LinearMap.add_apply,hf,hf,hf,map_add,map_add]
  obtain ⟨n,hn⟩ := linear_of_additive_field_two f hadd
  exact ⟨n,fun x w => LinearMap.congr_fun (hn x) w⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Many
