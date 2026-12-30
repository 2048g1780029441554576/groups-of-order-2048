module

public import Gruppen2048.LayerOffset

/-! Die zulässigen Restbewegungen kommen genau aus dem Kern der
gemeinsamen Schermatrix. Der dritte Parameter ist ein Existenzzeuge. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (x : Lower r)

abbrev Rest (r : Next A k) := ↥(LinearMap.ker (shearMatrix r))

private theorem drop_left {V : Type} [AddCommGroup V] (x y : V) (he : x = x+y) : y = 0 :=
  add_left_cancel (he.symm.trans (add_zero _).symm)

theorem move_ker (u : Params d e h k) :
    x = moveLower x u ↔ u ∈ LinearMap.ker (shearMatrix r) := by
  rw [Subtype.ext_iff,LinearMap.mem_ker]
  change x.val = x.val + shearMatrix r u ↔ _
  exact ⟨@drop_left (X d e h k) Prod.instAddCommGroup x.val (shearMatrix r u),
    fun h => by rw [h,add_zero]⟩

theorem has_offset (u : Rest r) :
    ∃ p, o.Offset x u.val.1 u.val.2.1 p := by
  obtain ⟨⟨a,b,z⟩,hu⟩ := u
  have he := (move_ker x _).mpr hu
  have hg : x.val.1 = x.val.1 + motionMap A.s A.S A.B (b,a) :=
    congrArg (fun y : Lower r => y.val.1) he
  have hh : o.g + x.val.1 = o.g + x.val.1 + motionMap A.s A.S A.B (b,a) := by
    rw [add_assoc]
    exact congrArg (o.g + ·) hg
  obtain ⟨i,w,hi,hw⟩ := prescribed a A b _ _ hh
  obtain ⟨p,hp⟩ := (o.liftable_matrix x x hi hw hg).mpr ⟨z,he⟩
  exact ⟨p,i,⟨w,hi,hw⟩,hp⟩

theorem offset_domain (a : Vec d →ₗ[F] Vec e) (b : Vec e →ₗ[F] Vec h) :
    (∃ p, o.Offset x a b p) ↔ ∃ z, (a,b,z) ∈ LinearMap.ker (shearMatrix r) := by
  constructor
  · rintro ⟨p,i,hi,he⟩
    obtain ⟨c,f,w,hw,hf,hg⟩ := unmove A (g:=o.g+x.val.1) (f:=o.g+x.val.1) i hi.first
    obtain ⟨rfl,rfl⟩ := hi.unique (c:=c) (f:=f) ⟨w,hw,hf⟩
    rw [add_assoc] at hg
    obtain ⟨z,hz⟩ := (o.liftable_matrix x x hw hf (add_left_cancel hg)).mp ⟨p,he⟩
    exact ⟨z,(move_ker x _).mp hz⟩
  · rintro ⟨z,hz⟩
    exact o.has_offset x ⟨(a,b,z),hz⟩

theorem periods_iff_rest (p : Pair d → Vec k) :
    p ∈ o.periods x ↔ ∃ u : Rest r, o.Offset x u.val.1 u.val.2.1 p := by
  constructor
  · intro hp
    obtain ⟨i,hi,he⟩ := (o.shift_equiv x x p).mp ((o.mem_periods x _).mp hp).symm
    obtain ⟨a,b,w,hw,hb,_⟩ := unmove A (g:=o.g+x.val.1) (f:=o.g+x.val.1) i hi
    have hh : o.Offset x a b p := ⟨i,⟨w,hw,hb⟩,he⟩
    obtain ⟨z,hz⟩ := (o.offset_domain x a b).mp ⟨p,hh⟩
    exact ⟨⟨(a,b,z),hz⟩,hh⟩
  · rintro ⟨u,hu⟩
    exact hu.mem

#print axioms offset_domain
#print axioms periods_iff_rest

end Gruppen2048.Binary.Fourth.Layer.Start
