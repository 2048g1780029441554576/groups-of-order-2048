module

public import Gruppen2048.CubicFoldHoms

/-! Die Zahl der stabilen Unterräume bis zur Dimension k ist unabhängig
von einer Liste von Kandidaten berechenbar. Für den Nachweis der
Vollständigkeit reichen daher paarweise verschiedene gültige Einträge
und der Vergleich ihrer Anzahl mit der unabhängigen Rangsumme. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
  {m k : ℕ} {fs : List ℕ}

def homWords (m k : ℕ) (fs : List ℕ) : ℕ :=
  ((inputRows k).map fun x => x.2 *
    2 ^ (k*m - boundedRank ((k+1)*m) (rawWords m k fs x.1 0))).sum

def stableCount (m k : ℕ) (fs : List ℕ) :=
  if k = 0 then 1 else homWords m k fs / frames k k

theorem homWords_eq (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V)
    (hf : Represents C f fs) (h0 : k ≠ 0) (h5 : k ≤ 5) :
    homWords m k fs = homSum f (smallReps k) := by
  rw [homWords,homSum,inputRows_eq h0 h5,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have ha := decode_encodes (inputRows_ok h0 h5 z hz)
  exact congrArg (z.2 * ·) ((raw_homs_card C f _ hf ha).trans (homs_card_nullity f _))

theorem stableCount_eq (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V)
    (hi : Function.Injective f) (hf : Represents C f fs) (h5 : k ≤ 5) :
    stableCount m k fs = Nat.card (AtMost f k) := by
  rw [stableCount]
  split
  next hz =>
    subst k
    exact (atMost_zero f).symm
  next hz =>
    have pos : 0 < frames k k := by
      let := finite_basis k
      rw [← basis_count]
      exact Nat.card_pos
    rw [homWords_eq C f hf hz h5,all_weighted f hi (smallReps_ok hz h5),Nat.mul_div_cancel _ pos]

end Gruppen2048.Binary.Third.Pairing.Fold
