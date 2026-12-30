module

public import Gruppen2048.FlatAllForms
public import Gruppen2048.FlatPlace

/-! Die Assoziativitätsgleichung muss nur auf dem Bild der normierten
Konjugationen gelöst werden. Ein solcher Faktorensatz und freie
quadratische Formen auf dem ganzen Quotienten liefern dann alle Modelle. -/

@[expose] public section

namespace Gruppen2048.Flat

open Binary Binary.Third

variable {N G : Type} [Group N] [Group G] {d j : ℕ}

namespace Factor

variable {α : Vec j → MulAut N}

def pull (p : Factor α) (r : Vec d →+ Vec j) : Factor (α ∘ r) where
  f x y := p.f (r x) (r y)
  left x := by rw [map_zero,p.left]
  right x := by rw [map_zero,p.right]
  cross x y a := by simp only [Function.comp_apply,map_add,p.cross]
  assoc x y z := by simp only [Function.comp_apply,map_add,p.assoc]

theorem descend (r : Vec d →+ Vec j) (l : Vec j →+ Vec d) (hl : Function.RightInverse l r) :
    Nonempty (Factor (α ∘ r)) ↔ Nonempty (Factor α) := by
  constructor
  · rintro ⟨p⟩
    have hh : (α ∘ r) ∘ l = α := funext (fun x => congrArg α (hl x))
    rw [← hh]
    exact ⟨p.pull l⟩
  · rintro ⟨p⟩
    exact ⟨p.pull r⟩

theorem cover (p : Factor α) (b : Centre N) (r : Vec d →+ Vec j)
    (q : Factor (α ∘ r)) :
    ∃ a : Coeff d, Nonempty (((p.pull r).family b a).Model ≃* q.Model) := by
  obtain ⟨a,g,_,_⟩ := (p.pull r).complete b q
  exact ⟨a,⟨g⟩⟩

theorem realize {α β : Vec d → MulAut N} (h : α = β) (p : Factor α) (b : Centre N)
    (q : Factor β) :
    ∃ a : Coeff d, Nonempty ((p.family b a).Model ≃* q.Model) := by
  subst β
  obtain ⟨a,g,_,_⟩ := p.complete b q
  exact ⟨a,⟨g⟩⟩

end Factor

namespace Chart

variable {K : Subgroup G} [K.Normal] (c : Chart K d)

def change (a : Vec d → K) (h : a 0 = 1) : Chart K d where
  proj := c.proj
  ker := c.ker
  s x := (a x).val * c.s x
  zero := by rw [h,Subgroup.coe_one,c.zero,one_mul]
  lift x := by rw [map_mul,c.member.mp (a x).property,one_mul,c.lift]

theorem change_action (a : Vec d → K) (h : a 0 = 1) (x : Vec d) :
    (c.change a h).action x = MulAut.conj (a x) * c.action x := by
  ext u
  change (a x).val * c.s x * u.val * ((a x).val * c.s x)⁻¹ =
    (a x).val * (c.s x * u.val * (c.s x)⁻¹) * (a x).val⁻¹
  group

theorem normalize (β : Vec j → MulAut K) (r : Vec d →+ Vec j) (hz : β 0 = 1)
    (hn : ∀ x, ∃ a : K, MulAut.conj a * c.action x = β (r x)) :
    ∃ e : Chart K d, e.action = β ∘ r ∧ e.proj = c.proj := by
  have hh (x : Vec d) : ∃ a : K, MulAut.conj a * c.action x = β (r x) ∧ (x=0 → a=1) := by
    by_cases h : x=0
    · exact ⟨1,by rw [h,map_zero,hz,c.factor.zero,map_one,one_mul],fun _ => rfl⟩
    obtain ⟨a,ha⟩ := hn x
    exact ⟨a,ha,fun he => (h he).elim⟩
  choose a ha using hh
  exact ⟨c.change a ((ha 0).2 rfl),funext (fun x => (c.change_action _ _ x).trans (ha x).1),rfl⟩

theorem from_image (b : Centre K) (β : Vec j → MulAut K) (r : Vec d →+ Vec j)
    (l : Vec j →+ Vec d) (hl : Function.RightInverse l r) (hz : β 0 = 1)
    (hn : ∀ x, ∃ a : K, MulAut.conj a * c.action x = β (r x)) :
    Nonempty (Factor β) ∧ ∀ p : Factor β, ∃ a : Factor.Coeff d,
      Nonempty (((p.pull r).family b a).Model ≃* G) := by
  obtain ⟨e,he,_⟩ := c.normalize β r hz hn
  refine ⟨(Factor.descend r l hl).mp ?_,fun p => ?_⟩
  · rw [← he]
    exact ⟨e.factor⟩
  obtain ⟨a,⟨g⟩⟩ := Factor.realize he.symm (p.pull r) b e.factor
  exact ⟨a,⟨g.trans e.iso⟩⟩

end Chart

namespace Frame

variable [Finite G] {h : ℕ} (p : Frame G (h+5)) (c : Chart p.core d)

theorem image_forms (s : Shape G (d+1) 2 (h+1)) (b : Centre p.core)
    (β : Vec j → MulAut p.core) (r : Vec d →+ Vec j)
    (l : Vec j →+ Vec d) (hl : Function.RightInverse l r) (hz : β 0 = 1)
    (hn : ∀ x, ∃ a : p.core, MulAut.conj a * c.action x = β (r x)) :
    Nonempty (Factor β) ∧ ∀ f : Factor β,
      (∃ a : Factor.Coeff d, Nonempty (((f.pull r).family b a).Model ≃* G)) ∧
      ∀ a : Factor.Coeff d, Shape ((f.pull r).family b a).Model (d+1) 2 (h+1) := by
  obtain ⟨hf,ha⟩ := c.from_image b β r l hl hz hn
  refine ⟨hf,fun f => ⟨ha f,fun a => ?_⟩⟩
  obtain ⟨e,he,_⟩ := c.normalize β r hz hn
  have aux : ∀ {α : Vec d → MulAut p.core}, α = e.action → ∀ q : Factor α,
      Shape q.Model (d+1) 2 (h+1) := by
    rintro α rfl q
    exact p.all_forms e q s
  exact aux he.symm ((f.pull r).family b a)

end Frame
end Gruppen2048.Flat
