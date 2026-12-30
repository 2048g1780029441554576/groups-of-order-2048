module

public import Gruppen2048.CubicFoldTable
public import Gruppen2048.CubicLineSum

/-! Die bereits ausgewerteten Terme vom Rang eins werden in der Summe
über alle Träger ausgelassen. Ihre Träger dienen weiterhin dazu, die
Vollständigkeit der Liste zu prüfen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d e : ℕ} (P : First d)

noncomputable def highPart (e : ℕ) (L : Submodule F (Target d)) :=
  if Module.finrank F L = 1 then 0 else pieceCount P L e

theorem higher_sum (he : e ≤ 6) [Fintype (Supports P e)] :
    Intrinsic.higherSum e P = ∑ L : Supports P e, highPart P e L.val := by
  classical
  let := Fintype.ofFinite (Intrinsic.TensorKey P e)
  let : ∀ L : Supports P e, Fintype (Layer P L.val) :=
    fun L => Fintype.ofFinite (Layer P L.val)
  let p := fun u : Intrinsic.TensorKey P e => Module.finrank F (tensorRows u.t) ≠ 1
  let f := fun u : Intrinsic.TensorKey P e => if p u then u.value else 0
  have hh : Intrinsic.higherSum e P = ∑ u, f u := by
    change (∑ z : Subtype p, z.val.value) = _
    rw [← Finset.sum_subtype (Finset.univ.filter p)
      (fun z => by simp [p]) Intrinsic.TensorKey.value,Finset.sum_filter]
  rw [hh,← (supportsEquiv P e).symm.sum_comp f,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun L _ => ?_
  simp only [f,p,supportsEquiv_symm_apply,key_rows_finrank,highPart]
  by_cases h : Module.finrank F L.val = 1
  · simp [h]
  · simp only [h,ne_eq,not_false_eq_true,ite_true,ite_false]
    exact layer_count P L he

theorem highPart_motion {Q : First d} (h : P * Q = Q * P) (he : e ≤ 6)
    (L K : Supports P e) (hk : L.val.map (pullPair Q) = K.val) :
    highPart P e L.val = highPart P e K.val := by
  have hr : Module.finrank F K.val = Module.finrank F L.val := by
    rw [← hk]
    have hmap : L.val.map (pullPair Q) = LinearMap.range ((pullPair Q).comp L.val.subtype) := by
      rw [LinearMap.range_comp,Submodule.range_subtype]
    have hi : Function.Injective ((pullPair Q).comp L.val.subtype) :=
      fun x y h => Subtype.ext (pull_injective Q h)
    rw [hmap,LinearMap.finrank_range_of_inj hi]
  rw [highPart,highPart,hr,piece_motion h he L K hk]

end Gruppen2048.Binary.Third.Pairing.Fold
