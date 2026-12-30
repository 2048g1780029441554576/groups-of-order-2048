module

public import Gruppen2048.CubicFoldDefs

/-!
# Zerlegung der Familie nach dem genauen Erzeugnis

Jede Tensorabbildung aus `family P L` besitzt ein eindeutig bestimmtes
Erzeugnis. Dieses ist ein unter `P` stabiler Unterraum von `L`. Damit zerfällt
die Familie in die Schichten der stabilen Unterräume, und die Summe `below`
ist die Summe aller Beiträge `exactSpan`. Durch Umstellen erhält man den
Beitrag des vollen Raums aus `below` und den echten stabilen Unterräumen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ} (P : First d) (L K : Submodule F (Target d))

/-! ### Unabhängigkeit von der gewählten Aufzählung -/

/-- Eine endliche Summe hängt nicht von der gewählten Aufzählung ab. -/
theorem layers_sum_inst {α : Type} (a b : Fintype α) (f : α → ℕ) :
    (@Finset.univ α a).sum f = (@Finset.univ α b).sum f := by
  rw [Subsingleton.elim a b]

/-- `below` als Summe bezüglich einer beliebigen Aufzählung der Familie. -/
theorem layers_below_sum (k : ℕ) [inst : Fintype (family P L)] :
    below P L K k = ∑ t : family P L, price P L K k t :=
  layers_sum_inst (Fintype.ofFinite (family P L)) inst
    (fun t => price P L K k t)

/-- `exactSpan` als Summe bezüglich einer beliebigen Aufzählung der Schicht. -/
theorem layers_exact_sum (k : ℕ) [inst : Fintype (Layer P L)] :
    exactSpan P L K k = ∑ t : Layer P L, price P L K k t.val :=
  layers_sum_inst (Fintype.ofFinite (Layer P L)) inst
    (fun t => price P L K k t.val)

/-! ### Die Zerlegung in Schichten -/

/-- Die Familie ist die disjunkte Vereinigung der Schichten aller stabilen
Unterräume von `L`. -/
noncomputable def layersEquiv :
    family P L ≃ Σ J : Under P L, Layer P J.val where
  toFun t :=
    have h := (mem_family P L t.val).mp t.property
    ⟨⟨tensorSpan t.val, ⟨h.2.2.2, stable_span P t.val h.2.2.1⟩⟩,
      ⟨⟨t.val, (mem_family P (tensorSpan t.val) t.val).mpr
        ⟨h.1, h.2.1, h.2.2.1, le_refl _⟩⟩, rfl⟩⟩
  invFun v :=
    have h := (mem_family P v.1.val v.2.val.val).mp v.2.val.property
    ⟨v.2.val.val, (mem_family P L v.2.val.val).mpr
      ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2 v.1.property.1⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨J, hJ⟩, ⟨⟨t, ht⟩, hs⟩⟩
    -- Der Index `J` ist durch das Erzeugnis von `t` bestimmt.
    have hs' : tensorSpan t = J := hs
    subst hs'
    rfl

/-- Der Beitrag einer Tensorabbildung hängt nicht davon ab, ob sie in der
Familie von `L` oder in der Schicht ihres Erzeugnisses betrachtet wird. -/
theorem layers_price (k : ℕ) (t : family P L) :
    price P L K k t =
      price P (layersEquiv P L t).1.val K k (layersEquiv P L t).2.val :=
  rfl

/-- `below` ist die Summe der genauen Beiträge aller stabilen Unterräume. -/
theorem below_eq (k : ℕ) [Fintype (Under P L)] :
    below P L K k = ∑ J : Under P L, exactSpan P J.val K k := by
  letI i₁ : Fintype (family P L) := Fintype.ofFinite _
  letI i₂ : ∀ J : Under P L, Fintype (Layer P J.val) :=
    fun J => Fintype.ofFinite _
  calc
    below P L K k = ∑ t : family P L, price P L K k t :=
      layers_below_sum P L K k
    _ = ∑ v : (Σ J : Under P L, Layer P J.val),
          price P v.1.val K k v.2.val :=
      Fintype.sum_equiv (layersEquiv P L)
        (fun t => price P L K k t)
        (fun v => price P v.1.val K k v.2.val)
        (fun t => layers_price P L K k t)
    _ = ∑ J : Under P L, ∑ u : Layer P J.val, price P J.val K k u.val :=
      Fintype.sum_sigma
        (fun v : (Σ J : Under P L, Layer P J.val) =>
          price P v.1.val K k v.2.val)
    _ = ∑ J : Under P L, exactSpan P J.val K k :=
      Finset.sum_congr rfl
        (fun J _ => (layers_exact_sum P J.val K k).symm)

/-! ### Echte stabile Unterräume -/

/-- Die echten stabilen Unterräume von `L`. -/
abbrev StrictUnder := {J : Submodule F (Target d) //
  J < L ∧ Stable (pullPair P) J}

instance strictUnder_finite : Finite (StrictUnder P L) := by
  have := sub_finite d
  unfold StrictUnder
  infer_instance

/-- Ein stabiler Raum `L` als größtes Element der eigenen Indexmenge. -/
abbrev wholeUnder (hL : Stable (pullPair P) L) : Under P L :=
  ⟨L, ⟨le_refl L, hL⟩⟩

/-- Entfernt man `L` selbst, so bleiben genau die echten stabilen
Unterräume übrig. -/
theorem layers_sum_strict (hL : Stable (pullPair P) L)
    [Fintype (Under P L)] [DecidableEq (Under P L)]
    [Fintype (StrictUnder P L)] (f : Submodule F (Target d) → ℕ) :
    (∑ J ∈ Finset.univ.erase (wholeUnder P L hL), f J.val) =
      ∑ J : StrictUnder P L, f J.val := by
  refine Finset.sum_bij'
    (fun (J : Under P L)
        (hJ : J ∈ Finset.univ.erase (wholeUnder P L hL)) =>
      (⟨J.val, ⟨lt_of_le_of_ne J.property.1
        (fun h => (Finset.mem_erase.mp hJ).1 (Subtype.ext h)),
        J.property.2⟩⟩ : StrictUnder P L))
    (fun (J : StrictUnder P L) _ =>
      (⟨J.val, ⟨le_of_lt J.property.1, J.property.2⟩⟩ : Under P L))
    ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_univ _
  · intro J hJ
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    have h' := congrArg (fun U : Under P L => U.val) h
    exact ne_of_lt J.property.1 h'
  · intro J hJ
    rfl
  · intro J hJ
    rfl
  · intro J hJ
    rfl

/-! ### Umkehrung -/

/-- Abspaltung des vollen Raums von der Summe über alle stabilen
Unterräume. -/
theorem below_split (hL : Stable (pullPair P) L) (k : ℕ)
    [Fintype (Under P L)] [DecidableEq (Under P L)] :
    (∑ J ∈ Finset.univ.erase (wholeUnder P L hL), exactSpan P J.val K k) +
      exactSpan P L K k = below P L K k := by
  rw [below_eq P L K k]
  exact Finset.sum_erase_add Finset.univ
    (fun J : Under P L => exactSpan P J.val K k)
    (Finset.mem_univ (wholeUnder P L hL))

/-- Additive Form der Umkehrung, ohne Subtraktion natürlicher Zahlen. -/
theorem strict_add_exactSpan (hL : Stable (pullPair P) L) (k : ℕ)
    [Fintype (StrictUnder P L)] :
    (∑ J : StrictUnder P L, exactSpan P J.val K k) + exactSpan P L K k =
      below P L K k := by
  classical
  letI : Fintype (Under P L) := Fintype.ofFinite _
  have hs : (∑ J ∈ Finset.univ.erase (wholeUnder P L hL),
      exactSpan P J.val K k) =
        ∑ J : StrictUnder P L, exactSpan P J.val K k :=
    layers_sum_strict P L hL (fun J => exactSpan P J K k)
  exact (congrArg (fun n : ℕ => n + exactSpan P L K k) hs).symm.trans
    (below_split P L K hL k)

/-- Umkehrformel: Für stabiles `L` ist der genaue Beitrag die Differenz aus
`below` und den Beiträgen der echten stabilen Unterräume. -/
theorem exactSpan_eq_sub (hL : Stable (pullPair P) L) (k : ℕ)
    [Fintype (StrictUnder P L)] :
    exactSpan P L K k =
      below P L K k - ∑ J : StrictUnder P L, exactSpan P J.val K k := by
  rw [← strict_add_exactSpan P L K hL k, Nat.add_sub_cancel_left]

/-- Dieselbe Umkehrformel mit der um `L` verminderten Indexmenge. -/
theorem exactSpan_eq_sub_erase (hL : Stable (pullPair P) L) (k : ℕ)
    [Fintype (Under P L)] [DecidableEq (Under P L)] :
    exactSpan P L K k = below P L K k -
      ∑ J ∈ Finset.univ.erase (wholeUnder P L hL),
        exactSpan P J.val K k := by
  rw [← below_split P L K hL k, Nat.add_sub_cancel_left]

/-- Ist `L` nicht stabil, so ist die Schicht von `L` leer und ihr Beitrag
verschwindet. -/
theorem exactSpan_unstable (hL : ¬ Stable (pullPair P) L) (k : ℕ) :
    exactSpan P L K k = 0 := by
  letI : Fintype (Layer P L) := Fintype.ofFinite _
  rw [layers_exact_sum P L K k]
  refine Finset.sum_eq_zero ?_
  intro t _
  have h := stable_span P t.val.val
    ((mem_family P L t.val.val).mp t.val.property).2.2.1
  rw [t.property] at h
  exact absurd h hL

end Gruppen2048.Binary.Third.Pairing.Fold
