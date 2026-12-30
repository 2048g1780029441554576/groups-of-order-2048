module

public import Gruppen2048.CubicExtension

/-! Die Hebung der Bilinearform führt zum kubischen Ausdruck aus
dem Übertrag der Quadrate und dem Term aus der Konjugationswirkung. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {v : Pair d → M} {s : Family d e}

theorem bit_proj (L : Layers M e h) (a : M) (u : F) :
    L.proj (bitLift a u) = u • L.proj a := by
  rcases scalar_cases u with rfl | rfl <;> simp [bitLift_zero,bitLift_one]

theorem bit_inc (L : Layers M e h) (z : Vec h) (u : F) :
    bitLift (L.inc z) u = L.inc (u • z) := by
  rcases scalar_cases u with rfl | rfl <;> simp [bitLift_zero,bitLift_one]

theorem Above.proj_lift (hv : L.Above s v) (x y : Vec d) :
    L.proj (sectionLift v x y) = cross s x y := by
  unfold Above at hv
  simp only [sectionLift,map_sum,bit_proj,hv,cross]

theorem Above.proj_factor (hv : L.Above s v) (c : Cochain d h) (x y : Vec d) :
    L.proj (L.factor v c x y) = cross s x y := by
  rw [factor,map_add,hv.proj_lift,L.proj_inc,add_zero]

theorem Above.lift_boundary (hv : L.Above s v) (x y z : Vec d) :
    sectionLift v x y + sectionLift v (x+y) z -
      sectionLift v x (y+z) - sectionLift v y z = L.inc (beta s L.square x y z) := by
  rw [sectionLift_delta v (fun p => L.fourth _),beta,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← L.dbl, hv p,bit_inc]

theorem Above.factor_boundary (hv : L.Above s v) (c : Cochain d h) (x y z : Vec d) :
    L.factor v c x y + L.factor v c (x+y) z -
      L.factor v c x (y+z) - L.factor v c y z =
        L.inc (beta s L.square x y z + delta c x y z) := by
  simp only [factor,delta,map_add,← hv.lift_boundary x y z]
  simp only [sub_eq_add_neg,neg_add,L.neg_inc]
  abel

theorem Above.cocycle_iff (hv : L.Above s v) (B : ActionData d e h) (c : Cochain d h) :
    L.Cocycle B (L.factor v c) ↔ delta c = defect s L.square B := by
  simp only [Cocycle,hv.factor_boundary,hv.proj_factor,L.inj.eq_iff]
  constructor
  · intro ht
    funext x y z
    change delta c x y z = beta s L.square x y z + B x (cross s y z)
    rw [← ht x y z,← add_assoc,twice,zero_add]
  · intro ht x y z
    rw [ht,defect,Pi.add_apply,Pi.add_apply,Pi.add_apply,← add_assoc,twice,zero_add]
    rfl

theorem factor_exists (L : Layers M e h) (hv : L.Above s v) (t : Vec d → Vec d → M)
    (ht : ∀ x y, L.proj (t x y) = cross s x y) :
    ∃ c, L.factor v c = t := by
  have hex (x y) : ∃ z, L.inc z = t x y - sectionLift v x y :=
    (L.exact _).mp (by rw [map_sub,ht,hv.proj_lift,sub_self])
  choose c hc using hex
  refine ⟨c,?_⟩
  funext x y
  rw [factor,hc]
  abel

end Gruppen2048.Binary.Third.Layers
