module

public import Gruppen2048.QuarticFlatManyFixed

/-! The subspace of scalar corrections identified by radical shears and middle characters. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {p : Data a} {j k : a.Q → a.Q → F}

noncomputable def Data.space (p : Data a) : Submodule F (Coeffs d) where
  carrier := {z | ∃ (T : Vec d →ₗ[F] Vec e) (L : Covec e), ∀ v, a.C v = 0 →
    Scalar.value z v = bit p.q (T v) + p.n v (T v) + L (quad a.S v)}
  zero_mem' := ⟨0,0,fun _ _ => by simp [Scalar.value,Third.diag_zero]⟩
  add_mem' := by
    rintro u v ⟨T,L,ht⟩ ⟨U,M,hu⟩
    refine ⟨T+U,L+M,fun x hx => ?_⟩
    rw [Scalar.add,ht x hx,hu x hx,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add]
    abel
  smul_mem' := by
    rintro c u ⟨T,L,ht⟩
    refine ⟨c • T,c • L,fun x hx => ?_⟩
    rw [Scalar.scale,ht x hx,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul]
    simp only [smul_eq_mul,mul_add]

theorem Data.mem_space (p : Data a) (z : Coeffs d) : z ∈ p.space ↔
    ∃ (T : Vec d →ₗ[F] Vec e) (L : Covec e), ∀ v, a.C v = 0 →
      Scalar.value z v = bit p.q (T v) + p.n v (T v) + L (quad a.S v) := Iff.rfl

theorem Realizes.offset (hj : Realizes p j) {f} (hf : Normal f) :
    Realizes p (fun x y => j x y + f x.2 y.2) := by
  refine ⟨hj.law.add (a.top_law hf),fun w => ?_,fun r hr x hx => ?_⟩
  · change a.middleSquare j w + f 0 0 = _
    rw [hj.square,hf.left,add_zero]
  · change j (firstFactor a.S r) x + f 0 x.2 + (j x (firstFactor a.S r) + f x.2 0) = _
    rw [hf.left,hf.right,add_zero,add_zero]
    exact hj.mark r hr x hx

theorem Realizes.adjust (hj : Realizes p j) (T : Vec d →ₗ[F] Vec e)
    (v) (hv : a.C v = 0) (ht : polar p.q (T v) = 0) :
    a.adjustment j T (0,v) = bit p.q (T v) + p.n v (T v) := by
  change a.middleSquare j (T v) + a.mix j (T v) (0,v) = _
  rw [hj.square,hj.mark _ ht (0,v) hv,bit_rad _ ht]

theorem Realizes.offset_eq (hj : Realizes p j) (q r : Coeffs d) :
    Code.shift q hj.code.sheet = Code.shift r hj.code.sheet ↔ q - r ∈ p.space := by
  change Code.sheet (correct hj.law hj.strong (Scalar.normal q)) =
    Code.sheet (correct hj.law hj.strong (Scalar.normal r)) ↔ _
  rw [radial_iff,p.mem_space]
  constructor
  · rintro ⟨T,L,ht⟩
    refine ⟨T,L,fun v hv => ?_⟩
    obtain ⟨hh,he⟩ := ht v hv
    rw [← hj.alt] at hh
    rw [Scalar.sub,← hj.adjust T v hv hh]
    exact he
  rintro ⟨T,L,ht⟩
  let U := (rad p.q).comp T
  have hu (v) : polar p.q (U v) = 0 := rad_mem _ _
  refine ⟨U,L,fun v hv => ⟨by rw [← hj.alt,hu],?_⟩⟩
  change Scalar.value q v - Scalar.value r v = _
  rw [← Scalar.sub,ht v hv,hj.adjust U v hv (hu _)]
  dsimp only [U,LinearMap.comp_apply]
  rw [p.n_rad,bit_rad _ (rad_mem _ _)]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Base.Many
