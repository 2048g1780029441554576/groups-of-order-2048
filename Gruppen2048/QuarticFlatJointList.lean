module

public import Gruppen2048.QuarticFlatJointSieve

/-! Complete enumeration from distinct witnesses and a matching upper bound. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {A B : Type} [Finite A] {xs : List B}

theorem list_tally (R : A → B → Prop) (h : ∀ b ∈ xs, ∃ a, R a b)
    (hu : ∀ a b c, R a b → R a c → b = c)
    (hn : xs.Nodup) (hc : Nat.card A ≤ xs.length) (f : A → ℕ) (g : B → ℕ)
    (he : ∀ a b, R a b → f a = g b) : tally f = (xs.map g).sum := by
  let := Fintype.ofFinite A
  choose p hp using fun i : Fin xs.length => h _ (xs.get_mem i)
  have hi : Function.Injective p := by
    intro i j hij
    have hh := hp i
    rw [hij] at hh
    exact List.nodup_iff_injective_get.mp hn (hu _ _ _ hh (hp j))
  have hs : Nat.card A = xs.length :=
    Nat.le_antisymm hc ((Nat.card_fin _).symm.trans_le (Nat.card_le_card_of_injective p hi))
  have hb : Function.Bijective p :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,(Nat.card_fin _).trans hs.symm⟩
  rw [tally,← Equiv.sum_comp (Equiv.ofBijective p hb) f,← Fin.sum_univ_getElem]
  refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
  rw [List.getElem_map]
  exact he _ _ (hp i)

theorem vec_tally {k : ℕ} (f : Vec k → ℕ) :
    tally f = ((List.range (2^k)).map fun x => f (unpack k x)).sum := by
  rw [tally,Subsingleton.elim (Fintype.ofFinite (Vec k)) (inferInstance : Fintype (Vec k)),
    Third.Pairing.unpack_sum]

end Gruppen2048.Binary.Fourth.Flat.Joint
