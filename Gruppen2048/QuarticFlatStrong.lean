module

public import Gruppen2048.QuarticFlatBase
public import Gruppen2048.CubicParent

/-! A nonzero skew component on the middle layer forces both bottom coordinates into the second term. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

open scoped commutatorElement

variable {d e : ℕ} {a : Base d e} {G H : Type} [Group G] [Group H]

theorem kills (a : Base d e) {x : a.Q} (hx : x ∈ series a.Q 1) : a.c x = 0 :=
  (congrArg a.C ((Frame.twist_mem_first _).mp hx)).trans (map_zero a.C)

theorem first (a : Base d e) (w : Vec e) : firstFactor a.S w ∈ series a.Q 1 :=
  (Frame.twist_mem_first _).mpr rfl

def Strong (a : Base d e) (j : a.Q → a.Q → F) : Prop :=
  ∃ x ∈ series a.Q 1, ∃ y ∈ series a.Q 1, j x y ≠ j y x

namespace Projection

variable (b : Projection a G)

theorem upper : series G 2 ≤ b.p.ker := by
  intro u hu
  have he := Subgroup.mem_map_of_mem b.p hu
  rw [series_map b.p b.surj,twist_second,Subgroup.mem_bot] at he
  exact he

include b in
theorem elementary : Flat.Elementary G := by
  intro x hx
  obtain ⟨i,j,rfl⟩ := b.cover x (b.upper hx)
  exact b.square i j

theorem tail_comm (x : G) (i j) :
    ⁅x,b.z i j⁆ = b.z 0 (a.c (b.p x) * i) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,
    b.flip,mul_assoc (b.z 0 _),b.add_right,zero_add,add_comm j]

theorem tail_last {x : G} (hx : x ∈ series G 3) : ∃ t, x = b.z 0 t := by
  let S : Subgroup G := {
    carrier := {u | ∃ t, u = b.z 0 t}
    one_mem' := ⟨0,b.identity.symm⟩
    mul_mem' := by
      rintro _ _ ⟨t,rfl⟩ ⟨k,rfl⟩
      exact ⟨t+k,by rw [b.add,zero_add]⟩
    inv_mem' := by
      rintro _ ⟨t,rfl⟩
      exact ⟨t,inv_eq_iff_mul_eq_one.mpr (by rw [← sq,b.square])⟩ }
  suffices series G 3 ≤ S from this hx
  rw [series_succ 2,sup_le_iff,Subgroup.closure_le,Subgroup.commutator_comm,Subgroup.commutator_le]
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    change v ^ 2 ∈ S; rw [b.elementary _ hv]; exact S.one_mem
  · intro u _ v hv
    obtain ⟨i,j,rfl⟩ := b.cover v (b.upper hv)
    exact ⟨_,b.tail_comm _ _ _⟩

theorem central (x : G) (t : F) : x * b.z 0 t = b.z 0 t * x := by rw [b.flip,mul_zero,add_zero]

include b in
theorem fourth : series G 4 = ⊥ := by
  apply (series_succ_eq_bot_iff 3).mpr
  refine ⟨fun _ h => b.elementary _ (series_antitone (by decide +kernel : 2 ≤ 3) h),?_⟩
  intro x hx
  obtain ⟨t,rfl⟩ := b.tail_last hx
  exact Subgroup.mem_center_iff.mpr fun u => b.central u t

theorem proj_first {x} (hx : x ∈ series G 1) : b.p x ∈ series a.Q 1 := by
  rw [← series_map b.p b.surj]; exact Subgroup.mem_map_of_mem _ hx

theorem comm_ax {x y : G} (hx : a.c (b.p x) = 0) (hy : a.c (b.p y) = 0)
    (i j k t) : Commute (b.z i j * x) (b.z k t * y) ↔ Commute x y := by
  rw [Commute,SemiconjBy,Commute,SemiconjBy,mul_assoc,mul_assoc (b.z k t),b.pass _ hx,
    b.pass _ hy,b.add_right,b.add_right,add_comm k,add_comm t,mul_right_inj]

theorem noncommute {j} (r : Reads b j) (hn : a.Strong j) :
    ∃ x ∈ series G 1, ∃ y ∈ series G 1, ¬ Commute x y := by
  obtain ⟨u,hu,v,hv,hj⟩ := hn
  have hc : u*v = v*u := (Subgroup.mem_center_iff.mp
    (((series_succ_eq_bot_iff 1).mp (twist_second a.S)).2 hv) u)
  have hc' : ¬ Commute (r.f u) (r.f v) := by
    intro he
    obtain ⟨i,hi⟩ := r.mul u v (a.kills hu) (a.kills hv)
    obtain ⟨k,hk⟩ := r.mul v u (a.kills hv) (a.kills hu)
    rw [he.eq,hk,hc] at hi
    exact hj (b.inj (mul_right_cancel hi.symm)).2
  rw [← series_map b.p b.surj] at hu hv
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hv
  obtain ⟨i,t,h1⟩ := b.fibres (r.proj (b.p x))
  obtain ⟨k,l,h2⟩ := b.fibres (r.proj (b.p y))
  rw [h1,h2,b.comm_ax (a.kills (b.proj_first hx)) (a.kills (b.proj_first hy))] at hc'
  exact ⟨x,hx,y,hy,hc'⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Projection
