module

public import Gruppen2048.FlatShort

@[expose] public section
namespace Gruppen2048.Flat.S

set_option maxHeartbeats 4000000
set_option Elab.async false

variable {i : I}

def pred (a : K i) : K i := elt (a.x.val - (if a.x.val < 16 then if a.x.val < 4 then 1 else 4 else 16))

def last (a : K i) : Fin 3 := if a.x.val < 16 then if a.x.val < 4 then 0 else 1 else 2

theorem shrink : ∀ i, ∀ a : K i, a = 1 ∨
    ((pred a).x < a.x ∧ pred a * gen (last a) = a) := by decide +kernel

theorem ind {P : K i → Prop} (h : P 1)
    (step : ∀ a, P a → ∀ k, P (a * gen k)) (x : K i) : P x := by
  induction x using WellFounded.induction (measure (fun a : K i => a.x.val)).wf with
  | h x ih =>
    rcases shrink i x with he|⟨hl,he⟩
    · exact he.symm ▸ h
    · exact he ▸ step (pred x) (ih _ hl) (last x)

theorem basic : ∀ i, ∀ a : K i, 1 * a = a ∧ a * 1 = a ∧ a⁻¹ * a = 1 := by decide +kernel

theorem assoc (ht : Triangle i) (x y z : K i) : (x*y)*z = x*(y*z) := by
  induction z using ind generalizing x y with
  | h => rw [(basic i _).2.1,(basic i _).2.1]
  | step a ih k => rw [← ht,← ht,← ht,ih]

theorem makeGroup (h : Triangle i) : Nonempty (Group (K i)) :=
  ⟨{ mul_assoc := assoc h
     one_mul := fun x => (basic i x).1
     mul_one := fun x => (basic i x).2.1
     inv_mul_cancel := fun x => (basic i x).2.2 }⟩

end Gruppen2048.Flat.S
