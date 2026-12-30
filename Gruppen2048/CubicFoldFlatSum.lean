module

public import Gruppen2048.CubicFoldCover
public import Mathlib.Algebra.BigOperators.Fin

/-! Für die Identität ist jeder Unterraum stabil. Die Summe über alle
Träger zerfällt deshalb in Summen über Unterräume fester Dimension.
Zusätzlich wird eine Summe mit drei Werten durch Anzahlen ausgedrückt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

open Gruppen2048.Binary.Third.Interval

/-- Summe einer Funktion über alle Unterräume der Dimension r. -/
noncomputable def byRank {d : ℕ} (f : Submodule F (Target d) → ℕ) (r : ℕ) : ℕ := by
  classical
  let := sub_finite d
  let := Fintype.ofFinite {L : Submodule F (Target d) // Module.finrank F L = r}
  exact ∑ L : {L : Submodule F (Target d) // Module.finrank F L = r}, f L.val

/-- Die Summe hängt nicht von der gewählten Aufzählung ab. -/
theorem byRank_eq {d : ℕ} (f : Submodule F (Target d) → ℕ) (r : ℕ)
    [Fintype {L : Submodule F (Target d) // Module.finrank F L = r}] :
    byRank f r =
      ∑ L : {L : Submodule F (Target d) // Module.finrank F L = r}, f L.val := by
  classical
  let := sub_finite d
  let t := {L : Submodule F (Target d) // Module.finrank F L = r}
  exact congrArg (fun inst : Fintype t => ∑ L ∈ @Finset.univ t inst, f L.val)
    (Subsingleton.elim (Fintype.ofFinite t) _)

/-- Eine Listensumme über einen Anfangsabschnitt als Summe über Fin n. -/
theorem range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    simp

/-- Unter der Identität ist jeder Unterraum stabil. -/
theorem stable_one {d : ℕ} (J : Submodule F (Target d)) :
    Stable (pullPair (1 : First d)) J := by
  intro x hx
  have h : pullPair (1 : First d) x = x := pullPair_one x
  have hm : pullPair (1 : First d) x ∈ J := by
    rw [h]
    exact hx
  exact hm

/-- Ein Unterraum mit zulässiger positiver Dimension ist ein Träger. -/
theorem rank_support {d e i : ℕ} {J : Submodule F (Target d)}
    (hi : i < min e (d+1)) (hJ : Module.finrank F J = i+1) :
    J ≠ ⊥ ∧ Module.finrank F J ≤ e ∧ Stable (pullPair (1 : First d)) J := by
  refine ⟨?_, ?_, stable_one J⟩
  · intro h
    have h0 : Module.finrank F (⊥ : Submodule F (Target d)) = 0 := by simp
    rw [h, h0] at hJ
    omega
  · omega

/-- Unterräume, geordnet nach ihrer um eins verminderten Dimension. -/
abbrev RankIndex (d e : ℕ) :=
  Σ i : Fin (min e (d+1)),
    {L : Submodule F (Target d) // Module.finrank F L = i.val+1}

/-- Der zu einem indizierten Unterraum gehörige Träger. -/
def rankSupport {d e : ℕ} (x : RankIndex d e) : Supports (1 : First d) e :=
  ⟨x.2.val, rank_support x.1.isLt x.2.property⟩

/-- Jeder Träger der Identität kommt genau einmal vor. -/
theorem rankSupport_bijective {d e : ℕ} :
    Function.Bijective (rankSupport (d := d) (e := e)) := by
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨L, hL⟩⟩ ⟨⟨j, hj⟩, ⟨K, hK⟩⟩ h
    have h' := congrArg (fun S : Supports (1 : First d) e => S.val) h
    have hLK : L = K := h'
    subst hLK
    have hij : i = j := Nat.add_right_cancel (hL.symm.trans hK)
    subst hij
    rfl
  · rintro ⟨J, hJ0, hJe, hJs⟩
    have hfin : Finite (Target d) := target_finite d
    have hmod : Module.Finite F (Target d) := by
      infer_instance
    have hd : Module.finrank F J ≤ d+1 :=
      (Submodule.finrank_le J).trans (target_dim d).le
    have hpos : Module.finrank F J ≠ 0 := by
      intro h
      exact hJ0 (Submodule.finrank_eq_zero.mp h)
    have hlt : Module.finrank F J - 1 < min e (d+1) := by omega
    have hr : Module.finrank F J = (Module.finrank F J - 1) + 1 := by omega
    exact ⟨⟨⟨Module.finrank F J - 1, hlt⟩, ⟨J, hr⟩⟩, rfl⟩

/-- Zerlegung der höheren Summe der Identität nach der Trägerdimension. -/
theorem higher_one {d e : ℕ} (he : e ≤ 6) :
    Intrinsic.higherSum e (1 : First d) =
      ((List.range (min e (d+1))).map fun i =>
        byRank (highPart (1 : First d) e) (i+1)).sum := by
  classical
  have hsub : Finite (Submodule F (Target d)) := sub_finite d
  let : Fintype (Supports (1 : First d) e) := Fintype.ofFinite _
  let : ∀ r : ℕ,
      Fintype {L : Submodule F (Target d) // Module.finrank F L = r} :=
    fun r => Fintype.ofFinite _
  have h1 : (∑ L : Supports (1 : First d) e, highPart (1 : First d) e L.val) =
      ∑ x : RankIndex d e, highPart (1 : First d) e (rankSupport x).val :=
    ((Equiv.ofBijective (rankSupport (d := d) (e := e))
      (rankSupport_bijective (d := d) (e := e))).sum_comp
        (fun L : Supports (1 : First d) e =>
          highPart (1 : First d) e L.val)).symm
  rw [higher_sum (1 : First d) he, h1, Fintype.sum_sigma, range_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (byRank_eq (highPart (1 : First d) e) (i.val+1)).symm

/-- Summe einer auf A konstanten und sonst verschwindenden Funktion. -/
theorem indicator_sum {X : Type} [Fintype X] (A : X → Prop) [DecidablePred A]
    (a : ℕ) :
    (∑ x, (if A x then a else 0)) = Nat.card {x // A x} * a := by
  have hcard : Nat.card {x // A x} = (Finset.univ.filter A).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- Summe dreier Indikatorfunktionen mit Gewichten. -/
theorem indicator_three {X : Type} [Fintype X] (A B C : X → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (a b c : ℕ) :
    (∑ x, ((if A x then a else 0) + (if B x then b else 0) +
      (if C x then c else 0))) =
      Nat.card {x // A x} * a + Nat.card {x // B x} * b +
        Nat.card {x // C x} * c := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    indicator_sum A a, indicator_sum B b, indicator_sum C c]

/-- Hilfsfassung mit einem eigenen Prädikat C für den Restbereich. -/
theorem three_sum_aux {X : Type} [Fintype X] (f : X → ℕ) (A B C : X → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (a b c : ℕ)
    (hab : ∀ x, A x → B x → False)
    (hC : ∀ x, C x ↔ (¬ A x ∧ ¬ B x))
    (ha : ∀ x, A x → f x = a) (hb : ∀ x, B x → f x = b)
    (hc : ∀ x, ¬ A x → ¬ B x → f x = c) :
    (∑ x, f x) = Nat.card {x // A x} * a + Nat.card {x // B x} * b +
      (Nat.card X - Nat.card {x // A x} - Nat.card {x // B x}) * c := by
  -- Allgemeine punktweise Zerlegung; sie wird für f und für 1 gebraucht.
  have split : ∀ (g : X → ℕ) (u v w : ℕ), (∀ x, A x → g x = u) →
      (∀ x, B x → g x = v) → (∀ x, ¬ A x → ¬ B x → g x = w) →
      (∑ x, g x) = Nat.card {x // A x} * u + Nat.card {x // B x} * v +
        Nat.card {x // C x} * w := by
    intro g u v w hu hv hw
    rw [← indicator_three A B C u v w]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hA : A x
    · have hB : ¬ B x := fun h => hab x hA h
      have hCx : ¬ C x := fun h => ((hC x).mp h).1 hA
      simp [hA, hB, hCx, hu x hA]
    · by_cases hB : B x
      · have hCx : ¬ C x := fun h => ((hC x).mp h).2 hB
        simp [hA, hB, hCx, hv x hB]
      · have hCx : C x := (hC x).mpr ⟨hA, hB⟩
        simp [hA, hB, hCx, hw x hA hB]
  have hone : (∑ _x : X, (1 : ℕ)) = Nat.card X := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  have htotal := hone.symm.trans
    (split (fun _ => 1) 1 1 1 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl))
  have hcount : Nat.card {x // C x} =
      Nat.card X - Nat.card {x // A x} - Nat.card {x // B x} := by
    omega
  rw [split f a b c ha hb hc, hcount]

/-- Eine Funktion mit Wert a auf A, Wert b auf B und Wert c auf dem Rest
wird durch die Anzahlen der drei Bereiche summiert. -/
theorem three_sum {X : Type} [Fintype X] (f : X → ℕ) (A B : X → Prop)
    (a b c : ℕ) (hab : ∀ x, A x → B x → False)
    (ha : ∀ x, A x → f x = a) (hb : ∀ x, B x → f x = b)
    (hc : ∀ x, ¬ A x → ¬ B x → f x = c) :
    (∑ x, f x) = Nat.card {x // A x} * a + Nat.card {x // B x} * b +
      (Nat.card X - Nat.card {x // A x} - Nat.card {x // B x}) * c := by
  classical
  exact three_sum_aux f A B (fun x => ¬ A x ∧ ¬ B x) a b c hab
    (fun _ => Iff.rfl) ha hb hc

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
