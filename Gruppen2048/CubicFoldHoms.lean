module

public import Gruppen2048.CubicFoldCarrier
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Die Anzahl der Verkettungsabbildungen `Vec k → V` wird durch binäre
Elimination berechnet: Der Verkettungsraum ist der Kern der Rohabbildung,
und deren Rang ist der beschränkte Rang der gepackten Spaltenliste. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {m k : ℕ} {fs as : List ℕ}

/-- Ohne Einschränkungsblock und mit Auswertung in Null ist der Kern der
Rohabbildung genau der Raum der Verkettungsabbildungen. -/
theorem raw_ker_homs (f : V →ₗ[F] V) (A : First k) :
    LinearMap.ker (raw f A (0 : Vec 0 →ₗ[F] Vec k) (0 : Vec k)) = homs f A := by
  ext X
  rw [LinearMap.mem_ker, mem_homs]
  constructor
  · intro h x
    have h1 : f.comp X - X.comp A.toLinearMap = 0 := congrArg Prod.fst h
    have h2 : f (X x) - X (A x) = 0 := LinearMap.congr_fun h1 x
    exact sub_eq_zero.mp h2
  · intro h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine LinearMap.ext fun v => ?_
      change f (X v) - X (A v) = 0
      exact sub_eq_zero.mpr (h v)
    · refine LinearMap.ext fun v => ?_
      change X ((0 : Vec 0 →ₗ[F] Vec k) v) = 0
      rw [LinearMap.zero_apply, map_zero]
    · change X 0 = 0
      exact map_zero X

/-- Der beschränkte Rang der Rohwörter zur Null ist der Rang der
Rohabbildung. -/
theorem raw_words_finrank (D : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents D f fs) (ha : Encodes A as) :
    boundedRank ((k+1)*m) (rawWords m k fs as 0) =
      Module.finrank F
        (LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) (0 : Vec k))) := by
  have h0 := unpack_zero k
  calc
    boundedRank ((k+1)*m) (rawWords m k fs as 0)
        = Module.finrank F
            (Submodule.span F (values ((k+1)*m) (rawWords m k fs as 0))) :=
          boundedRank_eq _ _
    _ = Module.finrank F
          ((LinearMap.range
            (raw f A (0 : Vec 0 →ₗ[F] Vec k) (0 : Vec k))).map (flatten D k)) := by
          rw [raw_words D f A hf ha 0, h0, raw_span D f A 0, Submodule.map_span]
    _ = Module.finrank F
          (LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) (0 : Vec k))) :=
          flatten_rank D _

variable [Module.Finite F V]

/-- Die Dimension des Raumes aller linearen Abbildungen `Vec k → V`,
abgelesen an der Anzahl der Matrizen. -/
theorem hom_finrank (D : V ≃ₗ[F] Vec m) (k : ℕ) :
    Module.finrank F (Vec k →ₗ[F] V) = k*m := by
  have : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  have hv : Nat.card (Vec (m*k)) = 2 ^ (m*k) := by
    exact (card_eq_two_pow_finrank (Vec (m*k))).trans
          (congrArg (fun n : ℕ => 2 ^ n) (Module.finrank_fin_fun F))
  have hc : 2 ^ Module.finrank F (Vec k →ₗ[F] V) = 2 ^ (k*m) := by
    rw [← card_eq_two_pow_finrank (Vec k →ₗ[F] V),
      Nat.card_congr (sampleEquiv D k), hv, Nat.mul_comm m k]
  exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective hc

/-- Rangsatz für die Rohabbildung: Der Rang der Rohwörter und die Dimension
des Verkettungsraumes ergänzen sich zu `k*m`. -/
theorem raw_rank_add_homs (D : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents D f fs) (ha : Encodes A as) :
    boundedRank ((k+1)*m) (rawWords m k fs as 0) +
      Module.finrank F (homs f A) = k*m := by
  have : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  have hn : Module.finrank F
        (LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) (0 : Vec k))) +
      Module.finrank F
        (LinearMap.ker (raw f A (0 : Vec 0 →ₗ[F] Vec k) (0 : Vec k))) =
      Module.finrank F (Vec k →ₗ[F] V) :=
    LinearMap.finrank_range_add_finrank_ker _
  rw [raw_ker_homs f A, hom_finrank D k] at hn
  rw [raw_words_finrank D f A hf ha]
  exact hn

/-- Der Rang der Rohwörter überschreitet die Dimension `k*m` nicht. -/
theorem raw_rank_le (D : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents D f fs) (ha : Encodes A as) :
    boundedRank ((k+1)*m) (rawWords m k fs as 0) ≤ k*m :=
  (Nat.le_add_right _ _).trans_eq (raw_rank_add_homs D f A hf ha)

/-- Die Dimension des Verkettungsraumes als berechenbare Differenz. -/
theorem raw_homs_finrank (D : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents D f fs) (ha : Encodes A as) :
    k*m - boundedRank ((k+1)*m) (rawWords m k fs as 0) =
      Module.finrank F (homs f A) := by
  have h := raw_rank_add_homs D f A hf ha
  rw [← h, Nat.add_sub_cancel_left]

/-- Die Anzahl der Verkettungsabbildungen, berechnet aus dem Rang der
gepackten Rohwörter. -/
theorem raw_homs_card (D : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents D f fs) (ha : Encodes A as) :
    2^(k*m - boundedRank ((k+1)*m) (rawWords m k fs as 0)) =
      Nat.card (homs f A) := by
  have : Module.Finite F (Vec k →ₗ[F] V) := lift_finite_hom
  rw [raw_homs_finrank D f A hf ha]
  exact (homs_card f A).symm

end Gruppen2048.Binary.Third.Pairing.Fold
