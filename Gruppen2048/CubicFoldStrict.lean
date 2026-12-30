module

public import Gruppen2048.CubicFoldStable
public import Gruppen2048.CubicIntervalRestrict
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Echte stabile Unterräume von `L` als stabile Unterräume kleinerer Dimension.

Die echten stabilen Unterräume eines stabilen Raums `L ≠ ⊥` entsprechen genau
den Unterräumen von `L`, die unter der eingeschränkten Abbildung stabil sind
und höchstens die Dimension `dim L - 1` haben. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

section Allgemein

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Ein vom Nullraum verschiedener Unterraum hat positive Dimension. -/
theorem strict_rank_pos (K : Submodule F V) (hne : K ≠ ⊥) :
    0 < Module.finrank F K :=
  lt_of_le_of_lt (Nat.zero_le _)
    (Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne))

/-- Das Urbild eines echten Unterraums von `K` hat höchstens die
Dimension `dim K - 1`. -/
theorem strict_comap_rank (J K : Submodule F V) (h : J < K) :
    Module.finrank F (J.comap K.subtype) ≤ Module.finrank F K - 1 := by
  have h1 : Module.finrank F J < Module.finrank F K :=
    Submodule.finrank_lt_finrank_of_lt h
  have h2 : Module.finrank F (J.comap K.subtype) = Module.finrank F J :=
    inside_dim J K (le_of_lt h)
  exact h2.le.trans (Nat.le_sub_one_of_lt h1)

/-- Ein Unterraum von `K ≠ ⊥` der Dimension höchstens `dim K - 1` hat als
Bild einen echten Unterraum von `K`. -/
theorem strict_map_lt (K : Submodule F V) (hne : K ≠ ⊥) (E : Submodule F K)
    (hE : Module.finrank F E ≤ Module.finrank F K - 1) :
    E.map K.subtype < K := by
  refine lt_of_le_of_ne (map_inside_le K E) ?_
  intro h
  have h1 : Module.finrank F (E.map K.subtype) = Module.finrank F K :=
    congrArg (fun U : Submodule F V => Module.finrank F U) h
  have h2 : Module.finrank F E = Module.finrank F K :=
    (map_inside_dim K E).symm.trans h1
  have h3 : 0 < Module.finrank F K := strict_rank_pos K hne
  rw [h2] at hE
  exact absurd hE (Nat.not_le_of_lt (Nat.sub_lt h3 Nat.one_pos))

/-- Allgemeine Fassung: Die echten stabilen Unterräume von `K ≠ ⊥` entsprechen
den stabilen Unterräumen in `K` der Dimension höchstens `dim K - 1`. -/
noncomputable def properEquiv (f : V →ₗ[F] V) (K : Submodule F V)
    (hk : Stable f K) (hne : K ≠ ⊥) :
    {J : Submodule F V // J < K ∧ Stable f J} ≃
      AtMost (inside f K hk) (Module.finrank F K - 1) where
  toFun J :=
    ⟨J.1.comap K.subtype,
      inside_stable f J.1 K J.2.2 hk,
      strict_comap_rank J.1 K J.2.1⟩
  invFun E :=
    ⟨E.1.map K.subtype,
      strict_map_lt K hne E.1 E.2.2,
      map_inside_stable f K hk E.1 E.2.1⟩
  left_inv J := Subtype.ext (map_comap_inside J.1 K (le_of_lt J.2.1))
  right_inv E := Subtype.ext (comap_map_inside K E.1)

end Allgemein

/-- Die echten stabilen Unterräume von `L ≠ ⊥` entsprechen den stabilen
Unterräumen in `L` der Dimension höchstens `dim L - 1`. -/
noncomputable def strictEquiv {d : ℕ} (P : First d) (L : Submodule F (Target d))
    (hL : Stable (pullPair P) L) (hne : L ≠ ⊥) :
    StrictUnder P L ≃
      AtMost (V := ↥L) (inside (pullPair P) L hL) (Module.finrank F L - 1) :=
  haveI : Module.Finite F (Target d) := carrier_target_finite d
  properEquiv (pullPair P) L hL hne

/-- Die Anzahl der echten stabilen Unterräume von `L ≠ ⊥` ist die Anzahl der
stabilen Unterräume in `L` der Dimension höchstens `dim L - 1`. -/
theorem strict_card {d : ℕ} (P : First d) (L : Submodule F (Target d))
    (hL : Stable (pullPair P) L) (hne : L ≠ ⊥) :
    Nat.card (StrictUnder P L) =
      Nat.card (AtMost (V := ↥L) (inside (pullPair P) L hL) (Module.finrank F L - 1)) :=
  Nat.card_congr (strictEquiv P L hL hne)

/-- Der Nullraum besitzt keine echten Unterräume. -/
theorem strict_bot {d : ℕ} (P : First d) :
    Nat.card (StrictUnder P ⊥) = 0 := by
  haveI : IsEmpty (StrictUnder P ⊥) := ⟨fun J => not_lt_bot J.2.1⟩
  exact Nat.card_of_isEmpty

end Gruppen2048.Binary.Third.Pairing.Fold
