module

public import Gruppen2048.FlatModel

/-! Die Faser zu einer verwirklichten Wirkung ist nach Wahl eines
Ausgangspunkts der volle Raum der quadratischen Formen. -/

@[expose] public section

namespace Gruppen2048.Flat.Factor

open Binary Binary.Third
open Binary.Fourth.Flat (Normal normal_bil)

variable {N : Type} [Group N] {n : ℕ} {α : Vec n → MulAut N} (p : Factor α) (b : Centre N)

abbrev Coeff (n : ℕ) := Pair n → Vec 1

def level (a : Coeff n) (x y : Vec n) : F := toField (bil a x y)

theorem normalized (a : Coeff n) : Normal (level a) := by
  apply normal_bil
  · intro x y z
    simp only [level,bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib,map_add]
  · intro x y z
    simp only [level,bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib,map_add]

def family (a : Coeff n) := p.twist b (normalized a)

theorem family_sq (a : Coeff n) (x : Vec n) :
    (p.family b a).f x x = p.f x x * b.bit (toField (diag a x)) := rfl

theorem complete (q : Factor α) : ∃ a : Coeff n, (p.family b a).Marked q := by
  obtain ⟨c,hc,he⟩ := p.difference q b
  obtain ⟨a,ha⟩ := hc.quad
  refine ⟨columns a.val,marked _ _ b (fun x => ?_)⟩
  rw [family_sq,he,ha,reconstruct _ a.property.1 a.property.2]

theorem separated {a d : Coeff n} (h : ∀ x, (p.family b a).f x x = (p.family b d).f x x) :
    a = d := by
  apply Third.diag_injective
  funext x
  have hh := h x
  rw [family_sq,family_sq] at hh
  exact toField_inj (b.inj (mul_left_cancel hh))

abbrev Classes (α : Vec n → MulAut N) := Quot (Marked (α := α))

def squares : Classes α → (Vec n → N) :=
  Quot.lift (fun q x => q.f x x) (fun u v h => funext (u.diagonal v b h))

noncomputable def classify : Coeff n ≃ Classes α := by
  let f : Coeff n → Classes α := fun a => Quot.mk _ (p.family b a)
  apply Equiv.ofBijective f
  constructor
  · intro a d h
    exact p.separated b (congrFun (congrArg (squares (α := α) b) h))
  · intro q
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨a,h⟩ := p.complete b q
      exact ⟨a,Quot.sound h⟩

include p b in
theorem classes_card : Nat.card (Classes α) = 2 ^ Fintype.card (Pair n) := by
  rw [← Nat.card_congr (p.classify b),Nat.card_eq_fintype_card]
  simp [Coeff,Vec,ZMod.card]

theorem four {β : Vec 4 → MulAut N} (q : Factor β) (c : Centre N) :
    Nat.card (Classes β) = 1024 := by
  rw [q.classes_card c]
  decide +kernel

theorem five {β : Vec 5 → MulAut N} (q : Factor β) (c : Centre N) :
    Nat.card (Classes β) = 32768 := by
  rw [q.classes_card c]
  decide +kernel

end Gruppen2048.Flat.Factor
