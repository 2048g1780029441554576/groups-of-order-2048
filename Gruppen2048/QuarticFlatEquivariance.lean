module

public import Gruppen2048.QuarticFlatParam

/-! Quadratic corrections transform by pullback under an arbitrary lift of a top-space change. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a b : Base d e} {j : a.Q → a.Q → F} {k : b.Q → b.Q → F}
  {g : BasisChange d}

theorem correct_transport (hj : a.Law j) (hn : a.Strong j) (hk : b.Law k) (hm : b.Strong k)
    (hu : Code.Over ⟨a,j,hj,hn⟩ ⟨b,k,hk,hm⟩ g) (q : Coeffs d) :
    Code.Over (correct hj hn (Scalar.normal q))
      (correct hk hm (Scalar.normal (changeCoeffs g 1 q))) g := by
  obtain ⟨P,l,hp,hc,h0,he⟩ := hu
  let r := changeCoeffs g 1 q
  have hd (v) : Scalar.form q v v = Scalar.form r (g v) (g v) := by
    change toField (diag q v) = toField (diag (changeColumns g 1 q) (g v))
    rw [changeColumns_diag]; rfl
  obtain ⟨m,hm0,hm'⟩ := (Scalar.normal q).split ((Scalar.normal r).pull g) hd
  refine ⟨P,fun x => l x + m x.2,hp,hc,?_,fun x y hx hy => ?_⟩
  · change l 1 + m 0 = 0
    rw [h0,hm0,zero_add]
  · change j x y + Scalar.form q x.2 y.2 + (l (x*y) + m (x.2+y.2)) =
      l x + m x.2 + (l y + m y.2) + (k (P x) (P y) + Scalar.form r (P x).2 (P y).2)
    erw [hp x,hp y]
    have hv : j x y + l (x*y) = l x + l y + k (P x) (P y) := he x y hx hy
    linear_combination hv + hm' x.2 y.2

namespace Pattern

variable {b : Pattern a} (hj : b.Realizes j)
    (hfix : g • Code.sheet ⟨a,j,hj.1,hj.strong⟩ = Code.sheet ⟨a,j,hj.1,hj.strong⟩)

include hfix in
theorem point_map (q : Coeffs d) :
    g • (point hj q).val = (point hj (changeCoeffs g 1 q)).val :=
  Code.move_iff.mpr (correct_transport _ _ _ _ (Code.fixed_iff _ _ |>.mp hfix) q)

include hfix in
theorem space_stable (he : e = 3) : b.space ≤ b.space.comap (changeCoeffs g 1) := by
  intro q hq
  have h : point hj q = point hj 0 := (point_eq he hj _ _).mpr (by rwa [sub_zero])
  have hz : point hj (changeCoeffs g 1 q) = point hj 0 := by
    apply Subtype.ext
    rw [← point_map hj hfix,h]
    exact (point_map hj hfix 0).trans (by rw [map_zero])
  simpa only [Submodule.mem_comap,sub_zero] using (point_eq he hj _ _).mp hz

end Pattern

end Gruppen2048.Binary.Fourth.Flat.Base
