module

public import Gruppen2048.CubicFoldCarrier

/-!
# Geprüfte Listen und gewichtete Summen

Eine endliche Liste beschreibt Elemente eines Untertyps und trägt Gewichte.
Sind die beschriebenen Elemente paarweise verschieden und stimmt die Länge
der Liste mit der Kardinalität des Untertyps überein, so ist die Summe der
Gewichte die Summe über den ganzen Untertyp. Ohne die Bedingung an die Länge
bleibt eine Abschätzung nach oben.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {A V : Type} {p : V → Prop}

/-! ### Hilfssätze -/

/-- Eine Liste, deren Bilder alle `p` erfüllen, hebt sich zu einer Liste
im Untertyp. -/
theorem verified_lift (xs : List A) (f : A → V) (hp : ∀ a ∈ xs, p (f a)) :
    ∃ ys : List (Subtype p), ys.map Subtype.val = xs.map f := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨ys, hy⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem a hb))
    exact ⟨⟨f a, hp a (by simp)⟩ :: ys, by simp only [List.map_cons, hy]⟩

/-- Die Summe der Gewichte stimmt mit der Summe über die gehobene Liste
überein. -/
theorem verified_transport (xs : List A) (f : A → V) (w : A → ℕ) (g : V → ℕ)
    (ys : List (Subtype p)) (hy : ys.map Subtype.val = xs.map f)
    (hw : ∀ a ∈ xs, w a = g (f a)) :
    (xs.map w).sum = (ys.map (fun z : Subtype p => g z.val)).sum := by
  have h : xs.map w = ys.map (fun z : Subtype p => g z.val) := by
    calc
      xs.map w = (xs.map f).map g := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => hw a ha)
      _ = (ys.map Subtype.val).map g := by rw [hy]
      _ = ys.map (fun z : Subtype p => g z.val) := by
        simp only [List.map_map, Function.comp_def]
  rw [h]

/-- Bei einer Liste ohne Wiederholungen ist die Listensumme die Summe über
die zugehörige endliche Menge. -/
theorem verified_toFinset_sum {S : Type} [DecidableEq S] (ys : List S)
    (h : S → ℕ) (hn : ys.Nodup) :
    (ys.map h).sum = ∑ z ∈ ys.toFinset, h z := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∉ ys.toFinset := by simpa using hn.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert ha, ih hn.2]

/-! ### Hauptsätze -/

/-- Eine geprüfte Liste ohne Wiederholungen, deren Länge die Kardinalität des
Untertyps ist, berechnet die Summe über den gesamten Untertyp. -/
theorem verified_sum (xs : List A) (f : A → V) (w : A → ℕ) (g : V → ℕ)
    [Fintype (Subtype p)] (hn : (xs.map f).Nodup)
    (hc : xs.length = Nat.card (Subtype p))
    (hp : ∀ a ∈ xs, p (f a)) (hw : ∀ a ∈ xs, w a = g (f a)) :
    (xs.map w).sum = ∑ z : Subtype p, g z.val := by
  classical
  obtain ⟨ys, hy⟩ := verified_lift xs f hp
  -- Verschiedene Werte haben verschiedene Hebungen.
  have hny : ys.Nodup :=
    List.Nodup.of_map Subtype.val (by rw [hy]; exact hn)
  have hl : ys.length = xs.length := by
    simpa only [List.length_map] using congrArg List.length hy
  -- Wegen der Kardinalität trifft die Liste jedes Element des Untertyps.
  have hu : ys.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hny, hl, hc, Nat.card_eq_fintype_card]
  rw [verified_transport xs f w g ys hy hw,
    verified_toFinset_sum ys (fun z : Subtype p => g z.val) hny, hu]

/-- Eine geprüfte Liste ohne Wiederholungen liefert stets eine untere Schranke
für die Summe über den gesamten Untertyp. -/
theorem verified_subsum (xs : List A) (f : A → V) (w : A → ℕ) (g : V → ℕ)
    [Fintype (Subtype p)] (hn : (xs.map f).Nodup)
    (hp : ∀ a ∈ xs, p (f a)) (hw : ∀ a ∈ xs, w a = g (f a)) :
    (xs.map w).sum ≤ ∑ z : Subtype p, g z.val := by
  classical
  obtain ⟨ys, hy⟩ := verified_lift xs f hp
  have hny : ys.Nodup :=
    List.Nodup.of_map Subtype.val (by rw [hy]; exact hn)
  rw [verified_transport xs f w g ys hy hw,
    verified_toFinset_sum ys (fun z : Subtype p => g z.val) hny]
  -- Der Rest der Summe über das Komplement ist eine natürliche Zahl.
  have h := Finset.sum_sdiff (f := fun z : Subtype p => g z.val)
    (Finset.subset_univ ys.toFinset)
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h)

end Gruppen2048.Binary.Third.Pairing.Fold
