module

public import Gruppen2048.PcLayerReady

/-!
# Starrheit des Endstücks bei gleicher Projektion

Die letzte Schicht einer Gruppe der Gestalt `p ++ [k]` ist zentral und
elementar abelsch. Ein Automorphismus, der mit der Projektion entlang dieser
Schicht verträglich ist, ändert jedes Element nur um einen zentralen Faktor
mit Quadrat eins. Er lässt daher alle Quadrate fest und somit die gesamte
Untergruppe `series G 1`.

Für Präsentationen folgt: Zwei Erzeugerlisten mit demselben Code und
denselben Bildern unter der Projektion stimmen auf jedem Endstück überein,
das in `series G 1` liegt.

Die Sätze stehen im Namensraum `Gruppen2048.PC`, damit die Punktnotation
für `Presents` verfügbar ist.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Ein Automorphismus, der mit der Projektion entlang der letzten Schicht
verträglich ist, lässt `series G 1` elementweise fest. -/
theorem fixed_tail_of_same_projection {G H : Type} [Group G] [Group H]
    {p : List ℕ} {k : ℕ}
    (hg : HasShape G (p ++ [k]))
    (π : G →* H) (hker : π.ker = series G p.length)
    (e : G ≃* G) (he : ∀ x, π (e x) = π x) {x : G} (hx : x ∈ series G 1) :
    e x = x := by
  -- Die letzte Schicht ist zentral und hat Exponent zwei.
  obtain ⟨hsq, hz⟩ := (series_succ_eq_bot_iff p.length).mp
    (hg.series_eq_bot (by simp) : series G (p.length + 1) = ⊥)
  -- Es genügt, die erzeugenden Quadrate zu betrachten.
  have hle : series G 1 ≤ e.toMonoidHom.eqLocus (MonoidHom.id G) := by
    rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g, rfl⟩
    change e (g ^ 2) = g ^ 2
    -- Die Abweichung von der Identität liegt im Kern der Projektion.
    have hd : e g * g⁻¹ ∈ series G p.length := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    have hc : Commute (e g * g⁻¹) g :=
      (Subgroup.mem_center_iff.mp (hz hd) g).symm
    calc e (g ^ 2) = (e g) ^ 2 := map_pow e g 2
      _ = (e g * g⁻¹ * g) ^ 2 := by rw [inv_mul_cancel_right]
      _ = (e g * g⁻¹) ^ 2 * g ^ 2 := hc.mul_pow 2
      _ = g ^ 2 := by rw [hsq _ hd, one_mul]
  exact hle hx

/-- Zwei Erzeugerlisten mit demselben Code und denselben Bildern unter der
Projektion entlang der letzten Schicht haben dasselbe Endstück, sofern
dieses in `series G 1` liegt. -/
theorem Presents.tail_eq_of_projection {G H : Type} [Group G] [Group H]
    {p : List ℕ} {k : ℕ} {ss : Code} {xs ys : List G}
    (hp : Presents ss xs) (hq : Presents ss ys)
    (hg : HasShape G (p ++ [k]))
    (π : G →* H) (hker : π.ker = series G p.length)
    (he : xs.map π = ys.map π) (d : ℕ)
    (ht : ∀ x ∈ xs.drop d, x ∈ series G 1) :
    xs.drop d = ys.drop d := by
  -- Der Automorphismus, der die erste Liste auf die zweite abbildet.
  obtain ⟨e, hmap⟩ := hp.exists_mulEquiv hq
  have hlist : ∀ zs : List G,
      zs.map (π.comp e.toMonoidHom) = (zs.map e).map π := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih => exact congrArg (List.cons (π (e z))) ih
  -- Beide Homomorphismen stimmen auf den Erzeugern überein, also überall.
  have hcomp : π.comp e.toMonoidHom = π := by
    apply hp.hom_ext_map
    rw [hlist xs, hmap]
    exact he.symm
  have hπ : ∀ x, π (e x) = π x := fun x => DFunLike.congr_fun hcomp x
  -- Das Endstück der ersten Liste bleibt elementweise fest.
  have hfix : (xs.drop d).map e = xs.drop d := by
    calc (xs.drop d).map e = (xs.drop d).map id :=
          List.map_congr_left fun x hx =>
            fixed_tail_of_same_projection hg π hker e hπ (ht x hx)
      _ = xs.drop d := List.map_id _
  rw [← hmap, ← List.map_drop, hfix]

end Gruppen2048.PC
