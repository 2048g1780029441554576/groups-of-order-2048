module
public import Gruppen2048.FlatVKernel

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {G : Type} [Group G] {p : Frame G 6} {d : Rad p} {i : Index}

namespace Entry
variable (c : Entry p d i)

@[simp] theorem jt : c.j i.t = p.r := by
  rw [Index.t,L.r_eq,map_commutatorElement,map_commutatorElement]
  exact congrArg₂ (fun x y => ⁅x,y⁆) c.jb c.jZ

@[simp] theorem jW : c.j i.W = p.w^4 := by
  rw [Index.W,← last_bit,map_pow,map_pow]
  exact congrArg (· ^ (4 : ℕ)) c.jb

def sub (c : Entry p d i) : Spine p i.old :=
  ⟨c.j.comp i.step.inc,c.inj.comp i.step.inj,c.jb,c.jZ⟩

variable [Finite G]

theorem mem (k : i.N) : c.j k ∈ p.core := by
  obtain ⟨k,s⟩ := k
  rw [← i.step.form k s,map_mul]
  apply mul_mem (show c.sub.j k ∈ p.core from c.sub.mem _)
  cases s
  · rw [ite_eq_right (by decide : false ≠ true),map_one]; exact one_mem _
  rw [ite_eq_left (rfl : true = true),show c.j i.step.top = d.h from c.jH]
  exact p.core_le d.mem

def into : i.N →* p.core := c.j.codRestrict _ c.mem

theorem onto (he : Nat.card (series G 1) = 128) : Function.Bijective c.into := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨fun _ _ h => c.inj (congrArg Subtype.val h),by rw [p.size_core,he,i.size]⟩

theorem range (he : Nat.card (series G 1) = 128) : c.j.range = p.core := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩; exact c.mem _
  intro x hx
  obtain ⟨y,hy⟩ := (c.onto he).2 ⟨x,hx⟩
  exact ⟨y,congrArg Subtype.val hy⟩

end Entry

theorem coordinates [Finite G] (h : Shape G 4 3 2) :
    ∃ (p : Frame G 6) (d : Rad p) (i : Index) (c : Entry p d i) (a : Chart p.core 3),
      c.j.range = p.core ∧ (∀ x, p.toAxes.A (a.s x) = 0) := by
  obtain ⟨t⟩ := h.tower
  obtain ⟨p⟩ := t.frame
  have he : Nat.card (series G 1) = 128 := by
    rw [h.size]
    decide +kernel
  obtain ⟨d⟩ := radical p he
  obtain ⟨i,⟨c⟩⟩ := entry p d
  have hd : Nat.card G = 2^(3+1) * Nat.card (series G 1) := by
    have hc := h.size 0
    rw [series_zero,Subgroup.card_top] at hc
    rw [hc,he]
    decide +kernel
  obtain ⟨a,ha⟩ := p.chart hd
  exact ⟨p,d,i,c,a,c.range he,ha⟩

end Gruppen2048.Flat.V
