module

public import Gruppen2048.FifthCount

/-! # Anschluss an die Profile [d,e,k,1,1] der Ordnung 2048 -/

@[expose] public section

namespace Gruppen2048.Fifth

open scoped commutatorElement
open Chain

theorem layer_of_profile {t : T} {p : List ℕ} (h : profile t = p) (i : ℕ) (hi : i < p.length) :
    layer t i = p[i] := by
  subst h
  simp [profile]

variable {d e k : ℕ} (a : Law 2048)

theorem weights (h : profile (isoType a) = [d,e,k,1,1]) :
    weight (isoType a) 5 = 0 ∧ weight (isoType a) 4 = 1 ∧ weight (isoType a) 3 = 2 ∧
    weight (isoType a) 2 = k+2 ∧ weight (isoType a) 1 = e+k+2 ∧ d+e+k+2 = 11 := by
  have hh : height (isoType a) = 5 := by rw [← profile_length,h]; rfl
  have h5 : weight (isoType a) 5 = 0 := by rw [← hh]; exact weight_height _
  have hl (i : ℕ) (hi : i < [d,e,k,1,1].length) := layer_of_profile h i hi
  have h0 := hl 0 (by simp); have h1 := hl 1 (by simp); have h2 := hl 2 (by simp)
  have h3 := hl 3 (by simp); have h4 := hl 4 (by simp)
  have m (i : ℕ) := weight_antitone (isoType a) (Nat.le_succ i)
  have m0 := m 0; have m1 := m 1; have m2 := m 2; have m3 := m 3; have m4 := m 4
  have s := weight_start (isoType a)
  simp only [layer,List.getElem_cons_zero,List.getElem_cons_succ,zero_add,Nat.reduceAdd,
    Nat.succ_eq_add_one] at *
  omega

/-- Jede Gruppe der Profile [d,e,k,1,1] erfüllt `Pair`. -/
theorem pair_of_profile (h : profile (isoType a) = [d,e,k,1,1]) : Pair (Carrier a) := by
  obtain ⟨h5,h4,h3,_⟩ := weights a h
  have c4 : Nat.card (series (Carrier a) 4) = 2 := by rw [order_series,h4,pow_one]
  refine ⟨⟨(weight_zero_iff a 5).mp h5⟩,?_,c4⟩
  have hc := Subgroup.relIndex_mul_card (series (Carrier a) 4) (series (Carrier a) 3)
  rw [inf_eq_left.mpr (series_antitone (Nat.le_succ 3)),c4,order_series,h3] at hc
  omega

/-- |N₀| = 2^(k+1) und |G/N₀| = 2^(d+e+1), sobald N₀ Index zwei in P₂ hat. -/
theorem radical_order (h : profile (isoType a) = [d,e,k,1,1])
    (hi : (radical (pair_of_profile a h).toFive).relIndex (series (Carrier a) 2) = 2) :
    Nat.card (radical (pair_of_profile a h).toFive) = 2^(k+1) ∧
    Nat.card (Carrier a ⧸ radical (pair_of_profile a h).toFive) = 2^(d+e+1) := by
  obtain ⟨_,_,_,h2,_,hs⟩ := weights a h
  have hc := Subgroup.relIndex_mul_card (radical (pair_of_profile a h).toFive) (series (Carrier a) 2)
  rw [inf_eq_left.mpr (radical_le _),hi,order_series,h2] at hc
  have h1 : Nat.card (radical (pair_of_profile a h).toFive) = 2^(k+1) := by
    have : 2^(k+2) = 2 * 2^(k+1) := by ring
    omega
  refine ⟨h1,?_⟩
  have hq := (radical (pair_of_profile a h).toFive).card_eq_card_quotient_mul_card_subgroup
  rw [h1,order_law] at hq
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (k+1))
  rw [← hq,← pow_add]
  congr 1; omega

theorem radical_order_cyc (h : profile (isoType a) = [d,e,k,1,1]) (hc : Cyc (Carrier a)) :
    Nat.card (radical (pair_of_profile a h).toFive) = 2^(k+1) ∧
    Nat.card (Carrier a ⧸ radical (pair_of_profile a h).toFive) = 2^(d+e+1) :=
  radical_order a h (cyc_index (pair_of_profile a h) hc)

end Gruppen2048.Fifth
