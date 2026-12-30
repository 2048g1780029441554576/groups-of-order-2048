module

public import Gruppen2048.LayerAboveZero

/-! Die möglichen oberen Verschiebungen zu vorgegebenen a,b bilden
eine additive Relation. Die Faser über (0,0) ist genau J. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Layers Third.Layers.Model

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (x : Lower r)

def Offset (a : Vec d →ₗ[F] Vec e) (b : Vec e →ₗ[F] Vec h) (p : Pair d → Vec k) : Prop :=
  ∃ i : o.GroupAt x ≃* o.GroupAt x, Marked A (o.g+x.val.1) i a b ∧ Exact (fun u v =>
    o.cocycle (x,0) u v - o.cocycle (x,0) (i u) (i v) - bil p u.val.1 v.val.1)

theorem offset_zero (p : Pair d → Vec k) :
    o.Offset x 0 0 p ↔ p ∈ J A.s 1 r.T r.C := by
  obtain ⟨f,hr,hf⟩ := make_factor (o.valid (x,0))
  have hs := read_spec (⟨(A,o.g+x.val.1),f⟩ : Fourth.Label d e h k)
  rw [hr] at hs
  rw [← central_test f.property.1 hs.2.1 hs.1 (A.over _) A.full p]
  unfold Offset
  rw [← hf]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨l,rfl⟩ := marked_zero_iff.mp hi
    exact ⟨l,he⟩
  · rintro ⟨l,he⟩
    exact ⟨_,marked_zero_iff.mpr ⟨l,rfl⟩,he⟩

variable {o x} {a c : Vec d →ₗ[F] Vec e} {b f : Vec e →ₗ[F] Vec h}
    {p q : Pair d → Vec k}

theorem Offset.add (hp : o.Offset x a b p) (hq : o.Offset x c f q) :
    o.Offset x (a+c) (b+f) (p+q) := by
  obtain ⟨i,hi,l,hl⟩ := hp
  obtain ⟨j,hj,m,hm⟩ := hq
  refine ⟨i.trans j,hi.trans hj,fun u => l u + m (i u),fun u v => ?_⟩
  have he := congrArg₂ (· + ·) (hl u v) (hm (i u) (i v))
  rw [zero_add] at he
  simp only [adjust,hi.first,MulEquiv.trans_apply,map_mul i,bil,Pi.add_apply,smul_add,
    Finset.sum_add_distrib] at he ⊢
  exact Eq.trans (by abel) he

theorem Offset.mem (hp : o.Offset x a b p) : p ∈ o.periods x := by
  obtain ⟨i,hi,he⟩ := hp
  exact ((o.shift_equiv x x p).mpr ⟨i,hi.first,he⟩).symm

theorem Offset.unique (hp : o.Offset x a b p) (hq : o.Offset x a b q) :
    p-q ∈ J A.s 1 r.T r.C := by
  apply (o.offset_zero x _).mp
  have ha : a+a = 0 := LinearMap.ext fun _ => twice _
  have hb : b+b = 0 := LinearMap.ext fun _ => twice _
  have hn : -q = q := funext fun _ => neg_eq_of_add_eq_zero_left (twice _)
  rw [sub_eq_add_neg,hn]
  simpa only [ha,hb] using hp.add hq

#print axioms offset_zero
#print axioms Offset.add
#print axioms Offset.unique

end Gruppen2048.Binary.Fourth.Layer.Start
