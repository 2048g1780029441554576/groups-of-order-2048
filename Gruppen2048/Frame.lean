module

public import Gruppen2048.Forms
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
Wie viele verschiedene Parameterfamilien können dieselbe Gruppe ergeben?
Für jede Wahl der beiden Basiswechsel kann höchstens eine Familie auftreten.
-/
@[expose] public section

namespace Gruppen2048.Binary

/-- Zahl geordneter linear unabhängiger m-Tupel im n-dimensionalen Binärraum. -/
def frames (n m : ℕ) := ∏ i ∈ Finset.range m, (2 ^ n - 2 ^ i : ℕ)

abbrev BasisChange (n : ℕ) := Vec n ≃ₗ[F] Vec n

theorem basis_count (n : ℕ) : Nat.card (BasisChange n) = frames n n := by
  let e := (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := F)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Vec n))
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, show Fintype.card F = 2 from ZMod.card 2]
  exact Fin.prod_univ_eq_prod_range (fun i => (2 ^ n - 2 ^ i : ℕ)) n

variable {d k : ℕ}

theorem family_count (h : k ≤ Fintype.card (Pair d)) :
    Nat.card (Family d k) = frames (Fintype.card (Pair d)) k := by
  unfold Family
  rw [card_linearIndependent, Module.finrank_fintype_fun_eq_card,
    show Fintype.card F = 2 from ZMod.card 2]
  · exact Fin.prod_univ_eq_prod_range (fun i => (2 ^ Fintype.card (Pair d) - 2 ^ i : ℕ)) k
  · rwa [Module.finrank_fintype_fun_eq_card]

private theorem fiber_bound {Y : Type} (f : Family d k → Y)
    (hinj : Function.Injective (quad (d := d) (k := k)))
    (hiso : ∀ s t, f s = f t →
      ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (quad s x) = quad t (b x))
    (y : Y) : Nat.card {s // f s = y} ≤ frames k k * frames d d := by
  classical
  by_cases hn : Nonempty {s // f s = y}
  · obtain ⟨s, hs⟩ := hn.some
    have choose_change (t : {t // f t = y}) :
        ∃ g : BasisChange k × BasisChange d, ∀ x, g.1 (quad s x) = quad t.val (g.2 x) := by
      obtain ⟨a, b, hab⟩ := hiso s t.val (hs.trans t.property.symm)
      exact ⟨(a, b), hab⟩
    choose g hg using choose_change
    have inj : Function.Injective g := by
      intro t u he
      apply Subtype.ext
      apply hinj
      funext x
      obtain ⟨z, rfl⟩ := (g u).2.surjective x
      have ht := hg t z
      rw [he] at ht
      exact ht.symm.trans (hg u z)
    let fin (n : ℕ) : Finite (BasisChange n) :=
      Finite.of_injective (fun a : BasisChange n => (a : Vec n → Vec n)) DFunLike.coe_injective
    rw [← basis_count, ← basis_count, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective g inj
  · have h : Nat.card {s // f s = y} = 0 := Nat.eq_zero_of_not_pos
      (fun h => hn (Nat.card_pos_iff.mp h).1)
    rw [h]
    exact Nat.zero_le _

theorem parameter_bound {Y : Type} [Finite Y] (f : Family d k → Y)
    (hd : k ≤ Fintype.card (Pair d))
    (hinj : Function.Injective (quad (d := d) (k := k)))
    (hiso : ∀ s t, f s = f t →
      ∃ (a : BasisChange k) (b : BasisChange d), ∀ x, a (quad s x) = quad t (b x)) :
    frames (Fintype.card (Pair d)) k ≤ Nat.card Y * (frames k k * frames d d) := by
  classical
  let := Fintype.ofFinite Y
  rw [← family_count hd, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    Nat.card_eq_fintype_card (α := Y)]
  simpa only [Finset.card_univ, smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun y => Nat.card {s // f s = y}) _
      (fun y _ => fiber_bound f hinj hiso y)

end Gruppen2048.Binary
