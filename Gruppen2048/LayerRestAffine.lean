module

public import Gruppen2048.LayerSlopeLaw

/-! Die Restscherung ist affin im unteren Vertreter, mit expliziter
Steigung. Das gilt nach jeder linearen Projektion, die J tötet. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (x : Lower r)
    {Y : Type} [AddCommGroup Y] [Module F Y] (π : (Pair d → Vec k) →ₗ[F] Y)
    (hj : J A.s 1 r.T r.C ≤ LinearMap.ker π)

theorem offset_slope (t : Rest r) :
    ∃ p, o.Offset 0 t.val.1 t.val.2.1 p ∧
      o.Offset x t.val.1 t.val.2.1 (p + slope x t.val.1 t.val.2.2) := by
  obtain ⟨⟨a,b,z⟩,ht⟩ := t
  let y : Lower r := 0
  have he := (move_ker y _).mpr ht
  have hg : y.val.1 = y.val.1 + motionMap A.s A.S A.B (b,a) :=
    congrArg (fun u : Lower r => u.val.1) he
  have hh : o.g + y.val.1 = o.g + y.val.1 + motionMap A.s A.S A.B (b,a) := by
    rw [add_assoc]
    exact congrArg (o.g + ·) hg
  obtain ⟨i,w,hi,hw⟩ := prescribed a A b _ _ hh
  obtain ⟨j,hj⟩ := rebase hi (o.g+x.val.1)
  obtain ⟨c,_,hc,_⟩ := hi.gap_pull (o.cap_law y) (o.cap_law y) (fun _ => rfl)
  obtain ⟨f,_,hf,_⟩ := hj.gap_pull (o.cap_law x) (o.cap_law x) (fun _ => rfl)
  obtain ⟨p,hp⟩ := o.correctable y hi hw hc ht
  have hh' := o.transfer_slope x y z hf hc p hp
  rw [show slope y a z = 0 from slope_zero _ _,sub_zero] at hh'
  exact ⟨p,o.recover_offset y hi hw hc z p hp,o.recover_offset x hj hw hf z _ hh'⟩

theorem rest_affine (t : Rest r) :
    o.restMap x π hj t = o.restMap 0 π hj t + π (slope x t.val.1 t.val.2.2) := by
  obtain ⟨p,h0,hx⟩ := o.offset_slope x t
  rw [o.restMap_apply x π hj t hx,o.restMap_apply 0 π hj t h0,map_add]

def slopeMap (t : Rest r) : Lower r →ₗ[F] (Pair d → Vec k) where
  toFun x := slope x t.val.1 t.val.2.2
  map_add' x y := slope_add x _ _ y
  map_smul' := descend_smul (fun x : Lower r => slope x t.val.1 t.val.2.2) (slope_zero _ _)

#print axioms offset_slope
#print axioms rest_affine

end Gruppen2048.Binary.Fourth.Layer.Start
