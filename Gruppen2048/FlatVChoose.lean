module
public import Gruppen2048.FlatVClean
public import Gruppen2048.FlatVBack

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {G : Type} [Group G] {i : Index}

def shifted (a : i.N →* i.N) (k : i.N) := (MulAut.conj k).toMonoidHom.comp a

theorem shift_apply (a : i.N →* i.N) (k x : i.N) :
    shifted a k x = k*a x*k⁻¹ := rfl

theorem shift_shift (a : i.N →* i.N) (k l : i.N) :
    shifted (shifted a k) l = shifted a (l*k) := by
  ext x
  simp only [shift_apply,mul_inv_rev,mul_assoc]

def num (x : i.N) := x.low.x.val + if x.flag then 128 else 0
def weight (a : i.N →* i.N) :=
  num (a i.Z)*65536 + num (a i.b)*256 + num (a i.H)

structure Least (a : i.N →* i.N) : Prop where
  neat : Index.neat (a i.Z).low
  small : ∀ k ∈ i.phi, Index.neat (shifted a k i.Z).low → weight a ≤ weight (shifted a k)

theorem minimum (a : i.N →* i.N) (ha : Index.odd (a i.Z) = true) :
    ∃ k ∈ i.phi, Least (shifted a k) := by
  classical
  let P (n : ℕ) := ∃ k ∈ i.phi, Index.neat (shifted a k i.Z).low ∧ weight (shifted a k) = n
  obtain ⟨k,hk,h⟩ := Index.clean _ ha
  have he : ∃ n, P n := ⟨_,k,hk,h,rfl⟩
  obtain ⟨x,hx,hn,hw⟩ := Nat.find_spec he
  refine ⟨x,hx,hn,fun y hy hs => ?_⟩
  rw [hw]
  rw [shift_shift] at hs ⊢
  exact Nat.find_min' he ⟨_,mul_mem hy hx,hs,rfl⟩

structure Normalized (a : i.N →* i.N) : Prop extends Least a where
  wb : a i.b * i.b⁻¹ ∈ i.floor 3
  wh : a i.H * i.H⁻¹ ∈ i.floor 4

structure Reduced (p : Triple i.N) : Prop extends Valid p where
  one : Normalized p.r.α
  two : Normalized p.s.α
  three : Normalized p.t.α

theorem Stamp.unique {N : Type} [Group N] {j : N →* G} (hj : Function.Injective j)
    {g : G} {r s : Step N} (hr : Stamp j g r) (hs : Stamp j g s) : r.α = s.α := by
  ext k
  exact hj (mul_right_cancel ((hr.push k).symm.trans (hs.push k)))

theorem Stamp.change {j : i.N →* G} (hj : Function.Injective j)
    {g : G} {r s : Step i.N} (hr : Stamp j g r) {k : i.N} (hs : Stamp j (j k*g) s) :
    s.α = shifted r.α k := by
  ext x
  apply hj
  apply mul_right_cancel (b:=j k*g)
  rw [← hs.push,shift_apply,map_mul,map_mul,map_inv,mul_assoc (j k) g,hr.push]
  group

namespace Entry
variable [Finite G] {p : Frame G 6} {d : Rad p} (c : Entry p d i)
    (hg : Shape G 4 3 2)

include hg in
theorem layers (n) (hn : 2 ≤ n) (hl : n ≤ 6) : (i.floor n).map c.j = series G n := by
  apply Subgroup.eq_of_le_of_card_ge (floor_lower (by rw [c.jb];exact p.hw) n hn hl)
  rw [hg.size,Index.card_image c.j c.inj,i.size_floor n hn hl]
  interval_cases n <;> exact le_rfl

include hg in
theorem layer1 : i.phi.map c.j = series G 1 := by
  apply Subgroup.eq_of_le_of_card_ge (phi_lower (by rw [c.jb];exact p.hw) (by rw [c.jH];exact d.mem))
  rw [hg.size,Index.card_image c.j c.inj,i.card_phi];exact le_rfl

include hg in
theorem norm {g : G} (ha : p.toAxes.A g = 0) {s : Step i.N} (h : Stamp c.j g s)
    (hn : Least s.α) : Normalized s.α := by
  refine ⟨hn,?_,?_⟩
  · apply (image_mem c.inj (c.layers hg 3 (by decide) (by decide))).mp
    rw [← h.bracket,c.jb]
    apply (bit_zero (i := 2)).mp
    rw [bit_swap,p.toAxes.action_zero p.hw p.aw,ha,mul_zero]
  apply (image_mem c.inj (c.layers hg 4 (by decide) (by decide))).mp
  rw [← h.bracket,c.jH,← commutatorElement_inv]
  exact inv_mem (d.deep₄ _)

include hg in
theorem choose (a : Chart p.core 3) (hc : c.j.range = p.core)
    (ha : ∀ x, p.toAxes.A (a.s x) = 0) (v : Vec 3) :
    ∃ x : G, a.proj x = Multiplicative.ofAdd v ∧
      ∀ s : Step i.N, Stamp c.j x s → Normalized s.α := by
  let g := a.s v
  have hu : series G 1 ≤ c.j.range := by rw [hc];exact p.core_le
  obtain ⟨r,h⟩ := stamp_of c.j c.inj g (fun y => by
    have hh := c.j.range.mul_mem (hu (comm_mem g (c.j y))) (show c.j y ∈ c.j.range from ⟨y,rfl⟩)
    rwa [commutatorElement_def,inv_mul_cancel_right] at hh) (hu (Binary.sq_mem _))
  have h₀ := upper_back c.inj (c.layer1 hg) (c.layers hg) h
  have hZ : Index.odd i.Z = true := by
    have ho : ∀ l, oddZ (z : K l) = true := by decide +kernel
    exact ho i.old
  obtain ⟨k,hk,hm⟩ := minimum r.α ((h₀.odd i.Z).trans hZ)
  have he : c.j k ∈ series G 1 := (image_mem c.inj (c.layer1 hg)).mpr hk
  refine ⟨c.j k*g,?_,fun s hs => c.norm hg ?_ hs ?_⟩
  · have hh : a.proj (c.j k) = 1 := by
      rw [← MonoidHom.mem_ker,a.ker];exact p.core_le he
    rw [map_mul,hh,one_mul];exact a.lift v
  · rw [p.toAxes.A_mul,p.A_zero he,zero_add];exact ha v
  rw [Stamp.change c.inj h hs]
  exact hm

end Entry
end Gruppen2048.Flat.V
