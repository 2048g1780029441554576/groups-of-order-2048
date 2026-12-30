module

public import Gruppen2048.Types
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Group.PUnit

/-!
Was `numberOfGroups` bedeutet: Die Zahl ist genau dann `N`, wenn es `N` paarweise
nicht isomorphe Gruppen der Ordnung `n` gibt, unter denen jede Gruppe dieser
Ordnung bis auf Isomorphie vorkommt. Die rechte Seite benutzt nur Begriffe aus
Mathlib und erfasst Gruppen in jedem Universum.
-/

@[expose] public section

namespace Gruppen2048

universe u

theorem numberOfGroups_eq_iff {n : ℕ} (hn : n ≠ 0) (N : ℕ) :
    numberOfGroups n = N ↔ ∃ (G : Fin N → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nat.card (G i) = n) ∧ (∀ i j, Nonempty (G i ≃* G j) → i = j) ∧
      ∀ (H : Type u) [Group H], Nat.card H = n → ∃ i, Nonempty (H ≃* G i) := by
  constructor
  · rintro rfl
    by_cases h0 : numberOfGroups n = 0
    · have he : IsEmpty (Types n) := (Nat.card_eq_zero.mp h0).resolve_right (not_infinite_iff_finite.mpr inferInstance)
      refine ⟨fun _ => Unit, fun _ => (inferInstance : Group Unit), fun i => absurd i.isLt (by omega),
        fun i => absurd i.isLt (by omega), fun H _ hH => ?_⟩
      have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hn)
      obtain ⟨a,_⟩ := represented H hH
      exact he.elim (isoType a)
    have hp : Nat.card (Types n) ≠ 0 := h0
    let e : Types n ≃ Fin (numberOfGroups n) := (Nat.equivFinOfCardPos (α := Types n) hp)
    refine ⟨fun i => Carrier (e.symm i).out, fun i => inferInstance, fun i => card_carrier _, ?_, ?_⟩
    · intro i j h
      have := (isoType_eq_iff _ _).mpr h
      rw [isoType,isoType,Quotient.out_eq,Quotient.out_eq] at this
      exact e.symm.injective this
    · intro H _ hH
      have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hn)
      obtain ⟨a,⟨f⟩⟩ := represented H hH
      refine ⟨e (isoType a),?_⟩
      have h : isoType a = isoType (e.symm (e (isoType a))).out := by
        rw [isoType,isoType,Quotient.out_eq,Equiv.symm_apply_apply]
      obtain ⟨g⟩ := (isoType_eq_iff _ _).mp h
      exact ⟨f.symm.trans g⟩
  · rintro ⟨G,_,hc,hd,ha⟩
    have hf (i : Fin N) : Finite (G i) := Nat.finite_of_card_ne_zero (hc i ▸ hn)
    choose a f using fun i => represented (G i) (hc i)
    have hb : Function.Bijective fun i => isoType (a i) := by
      constructor
      · intro i j h
        obtain ⟨g⟩ := (isoType_eq_iff _ _).mp h
        exact hd i j ⟨((f i).some.symm.trans g).trans (f j).some⟩
      · intro t
        obtain ⟨b,rfl⟩ := Quotient.exists_rep t
        obtain ⟨i,⟨g⟩⟩ := ha (ULift.{u} (Carrier b)) (by rw [Nat.card_congr Equiv.ulift,card_carrier])
        exact ⟨i,(isoType_eq_iff _ _).mpr ⟨((f i).some.trans g.symm).trans MulEquiv.ulift⟩⟩
    rw [numberOfGroups,← Nat.card_congr (Equiv.ofBijective _ hb),Nat.card_fin]

end Gruppen2048
