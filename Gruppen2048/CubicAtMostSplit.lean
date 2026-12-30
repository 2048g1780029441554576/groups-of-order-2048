module

public import Gruppen2048.CubicAtMost

/-!
# Zerlegung nach der größten zugelassenen Dimension

Ein invarianter Unterraum der Dimension höchstens `k + 1` hat entweder die
Dimension höchstens `k` oder genau die Dimension `k + 1`. Daraus folgt eine
Rekursion für die Anzahl der invarianten Unterräume beschränkter Dimension.
Der Anfangswert ist `1`, denn nur der Nullraum hat die Dimension null.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

section Zerlegung

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Zusammenfügen der beiden Fälle: Dimension höchstens `k` oder genau `k + 1`. -/
def atMostJoin (f : V →ₗ[F] V) (k : ℕ) :
    AtMost f k ⊕ Planes f (k + 1) → AtMost f (k + 1)
  | Sum.inl E => ⟨E.val, E.2.1, le_trans E.2.2 (Nat.le_succ k)⟩
  | Sum.inr E => ⟨E.val, E.2.1, le_of_eq E.2.2⟩

/-- Die beiden Fälle schließen sich aus, und in jedem Fall ist der Unterraum
durch sein Bild bestimmt. -/
theorem atMostJoin_injective (f : V →ₗ[F] V) (k : ℕ) :
    Function.Injective (atMostJoin f k) := by
  rintro (A | A) (B | B) h
  · have hv : A.val = B.val := congrArg (fun Z : AtMost f (k+1) => Z.val) h
    exact congrArg Sum.inl (Subtype.ext hv)
  · exfalso
    have hv : A.val = B.val := congrArg (fun Z : AtMost f (k+1) => Z.val) h
    have hA : Module.finrank F A.val ≤ k := A.2.2
    have hB : Module.finrank F B.val = k + 1 := B.2.2
    rw [hv, hB] at hA
    exact Nat.not_succ_le_self k hA
  · exfalso
    have hv : A.val = B.val := congrArg (fun Z : AtMost f (k+1) => Z.val) h
    have hA : Module.finrank F A.val = k + 1 := A.2.2
    have hB : Module.finrank F B.val ≤ k := B.2.2
    rw [← hv, hA] at hB
    exact Nat.not_succ_le_self k hB
  · have hv : A.val = B.val := congrArg (fun Z : AtMost f (k+1) => Z.val) h
    exact congrArg Sum.inr (Subtype.ext hv)

/-- Jeder invariante Unterraum der Dimension höchstens `k + 1` fällt unter
einen der beiden Fälle. -/
theorem atMostJoin_surjective (f : V →ₗ[F] V) (k : ℕ) :
    Function.Surjective (atMostJoin f k) := by
  intro E
  by_cases h : Module.finrank F E.val ≤ k
  · exact ⟨Sum.inl ⟨E.val, E.2.1, h⟩, Subtype.ext rfl⟩
  · have he : Module.finrank F E.val = k + 1 :=
      le_antisymm E.2.2 (Nat.lt_of_not_le h)
    exact ⟨Sum.inr ⟨E.val, E.2.1, he⟩, Subtype.ext rfl⟩

/-- Die Zerlegung als Äquivalenz. -/
noncomputable def atMostSplit (f : V →ₗ[F] V) (k : ℕ) :
    AtMost f k ⊕ Planes f (k + 1) ≃ AtMost f (k + 1) :=
  Equiv.ofBijective (atMostJoin f k)
    ⟨atMostJoin_injective f k, atMostJoin_surjective f k⟩

end Zerlegung

section Anzahl

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Ein endlich erzeugter Raum über `F` hat nur endlich viele Unterräume. -/
theorem finite_submodules_split : Finite (Submodule F V) := by
  have hV : Finite V := finite_of_moduleFinite V
  refine Finite.of_injective
    (fun E : Submodule F V => (fun x : V => x ∈ E)) ?_
  intro A B h
  exact Submodule.ext (fun x => iff_of_eq (congrFun h x))

/-- Ein Unterraum der Dimension höchstens null ist der Nullraum. -/
theorem eq_bot_of_dim_le_zero (E : Submodule F V)
    (h : Module.finrank F E ≤ 0) : E = ⊥ := by
  have hV : Finite V := finite_of_moduleFinite V
  have hE : Finite E :=
    Finite.of_injective (fun x : E => x.val) Subtype.val_injective
  have hm : Module.Finite F E := moduleFinite_of_finite E
  have hc : Nat.card E = 1 := by
    rw [card_eq_two_pow_finrank E, Nat.le_zero.mp h, pow_zero]
  have hs : Subsingleton E := (Nat.card_eq_one_iff_unique.mp hc).1
  refine le_antisymm ?_ bot_le
  intro x hx
  have h0 : (⟨x, hx⟩ : E) = 0 := Subsingleton.elim _ _
  exact (Submodule.mem_bot F).mpr (congrArg Subtype.val h0)

/-- Rekursion: Beim Übergang von `k` zu `k + 1` kommen genau die invarianten
Unterräume der Dimension `k + 1` hinzu. -/
theorem atMost_succ (f : V →ₗ[F] V) (k : ℕ) :
    Nat.card (AtMost f (k + 1)) =
      Nat.card (AtMost f k) + Nat.card (Planes f (k + 1)) := by
  have hS : Finite (Submodule F V) := finite_submodules_split
  have hA : Finite (AtMost f k) :=
    Finite.of_injective (fun E : AtMost f k => E.val) Subtype.val_injective
  have hP : Finite (Planes f (k + 1)) :=
    Finite.of_injective (fun E : Planes f (k + 1) => E.val) Subtype.val_injective
  exact (Nat.card_congr (atMostSplit f k)).symm.trans Nat.card_sum

/-- Anfangswert: Nur der Nullraum hat die Dimension höchstens null. -/
theorem atMost_zero (f : V →ₗ[F] V) : Nat.card (AtMost f 0) = 1 := by
  have hs : Subsingleton (AtMost f 0) :=
    ⟨fun A B => Subtype.ext
      ((eq_bot_of_dim_le_zero A.val A.2.2).trans
        (eq_bot_of_dim_le_zero B.val B.2.2).symm)⟩
  have hstab : Stable f (⊥ : Submodule F V) := by
    intro x hx
    have h0 : x = 0 := (Submodule.mem_bot F).mp hx
    exact (Submodule.mem_bot F).mpr (by rw [h0, map_zero])
  have hdim : Module.finrank F (⊥ : Submodule F V) ≤ 0 := by
    exact le_of_eq (finrank_bot F V)
  have hn : Nonempty (AtMost f 0) := ⟨⟨⊥, hstab, hdim⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hs, hn⟩

end Anzahl

end Gruppen2048.Binary.Third.Interval
