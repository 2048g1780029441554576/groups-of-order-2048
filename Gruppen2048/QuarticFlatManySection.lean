module

public import Gruppen2048.QuarticFlatManyRestrict

/-! Choose the scalar coordinate so that the carry is the product of the two square bits. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

abbrev M (s : Covec e) := Third.Carrier (scalar s)
abbrev L (s : Covec e) := standardLayers (scalar s)

structure Section (s : Covec e) where
  read : M s → F
  inc : ∀ z, read ((L s).inc z) = toField z
  add : ∀ x y, read (x+y) = read x + read y + s ((L s).proj x) * s ((L s).proj y)

theorem section_exists (s : Covec e) : Nonempty (Section s) := by
  let f (u v) := toField (carrierTwist (scalar s) u v)
  have hf : Normal f := normal_bil
    (fun u v w => by simp only [f,carrierTwist_add_left,map_add])
    (fun u v w => by simp only [f,carrierTwist_add_right,map_add])
  have hg : Normal (fun u v => s u * s v) :=
    normal_bil (fun x y z => by rw [map_add,add_mul]) (fun x y z => by rw [map_add,mul_add])
  obtain ⟨k,hk,he⟩ := hf.split hg (fun x => by
    rw [Single.scalar_square]; unfold f; rw [carrierTwist_self]; rfl)
  let r (x : M s) := toField (carrierFibre x) + k (carrierBase x)
  refine ⟨⟨r,fun z => ?_,fun x y => ?_⟩⟩
  · change toField z + k 0 = _
    rw [hk,add_zero]
  simp only [r,carrierFibre_add,carrierBase_add,map_add]
  unfold f at he
  rw [add_assoc _ (toField (carrierTwist _ _ _)),he]
  change _ = _ + s (carrierBase x) * s (carrierBase y)
  abel

variable {s : Covec e} (q : Section s)

theorem Section.zero : q.read 0 = 0 := by
  have h := q.inc 0
  rwa [map_zero,map_zero] at h

theorem Section.inc_add (x) (z : Vec 1) :
    q.read (x + (L s).inc z) = q.read x + toField z := by
  rw [q.add,q.inc,Layers.proj_inc,map_zero,mul_zero,add_zero]

theorem Section.splits : (L s).Splits (fun x => fromField (q.read x)) := by
  refine ⟨by rw [q.zero,map_zero],fun z => ?_,fun x y hx _ => ?_⟩
  · rw [q.inc]
    exact toField_inj (toField_from _)
  have he : s ((L s).proj x) = 0 := by
    have hh := (carrier_double_eq_zero_iff x).mp hx
    exact (congrArg toField hh).trans (map_zero _)
  rw [q.add,he,zero_mul,add_zero,map_add]

end Gruppen2048.Binary.Fourth.Flat.Base.Many
