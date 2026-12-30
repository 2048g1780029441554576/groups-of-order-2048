module

public import Gruppen2048.OneDimensional
public import Gruppen2048.AllMaps

/-! Die Hilfszählung mit Zielraumdimension 1 für den Rang 9. -/

@[expose] public section

namespace Gruppen2048.Binary

theorem scalar_upper_odd (n : ℕ) : Nat.card (ScalarTypes (2*n+1)) ≤ 3*n+2 := by
  induction n with
  | zero =>
    let f : ScalarTypes 1 → F := fun c => c.out.val 1
    have hf : Function.Injective f := by
      intro c e h
      rw [← c.out_eq, ← e.out_eq]
      apply (scalarClass_eq c.out e.out).mpr
      refine ⟨LinearEquiv.refl _ _, fun x => ?_⟩
      have bit : ∀ x : Vec 1, x = 0 ∨ x = 1 := by
        intro v
        have h1 : ∀ z : F, z = 0 ∨ z = 1 := by decide
        rcases h1 (v 0) with hz | hz
        · exact Or.inl (funext fun i => by rw [Fin.eq_zero i]; exact hz)
        · exact Or.inr (funext fun i => by rw [Fin.eq_zero i]; exact hz)
      rcases bit x with rfl | rfl
      · exact c.out.property.1.trans e.out.property.1.symm
      · exact h
    have h := Nat.card_le_card_of_injective f hf
    rw [Nat.card_zmod] at h
    exact h
  | succ n ih =>
    rw [show 2*n.succ+1 = 2*n+1+2 by omega]
    exact (ScalarUpper.step (2*n+1)).trans (by omega)

def flatten (d : ℕ) (s : AllMaps d 1) : Scalar d :=
  ⟨fun x => s.val x 0, congrFun s.property.1 0, fun x y z => congrFun (s.property.2 x y z) 0⟩

theorem all_one_eq_scalar (d : ℕ) : Nat.card (AllTypes d 1) = Nat.card (ScalarTypes d) := by
  have he (q r : AllMaps d 1) :
      allClass q = allClass r ↔ scalarClass (flatten d q) = scalarClass (flatten d r) := by
    rw [allClass_eq, scalarClass_eq]
    constructor
    · rintro ⟨a,b,h⟩
      refine ⟨b, fun x => ?_⟩
      have hx := h x
      rw [basis_one] at hx
      exact congrFun hx 0
    · rintro ⟨b,h⟩
      refine ⟨LinearEquiv.refl _ _, b, fun x => ?_⟩
      funext i
      rw [Fin.eq_zero i]
      exact h x
  let f : AllTypes d 1 → ScalarTypes d := Quotient.lift (fun q => scalarClass (flatten d q))
    (fun q r h => (he q r).mp (Quotient.sound h))
  have hf : Function.Bijective f := by
    constructor
    · intro u v
      refine Quotient.inductionOn₂ u v ?_
      exact fun q r => (he q r).mpr
    · intro v
      obtain ⟨q, rfl⟩ := Quotient.exists_rep v
      let g : AllMaps d 1 := ⟨fun x _ => q.val x, funext (fun _ => q.property.1),
        fun x y z => funext (fun _ => q.property.2 x y z)⟩
      exact ⟨allClass g, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

end Gruppen2048.Binary
