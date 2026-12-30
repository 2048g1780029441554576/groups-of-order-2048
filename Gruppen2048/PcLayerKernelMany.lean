module

public import Gruppen2048.PcLayerShiftsMany
public import Gruppen2048.PcLayerFirst

/-!
# Erzeugerwechsel über der festen Markierung bei beliebig vielen Erzeugern

Verallgemeinerung von zwei auf `d` Erzeuger. An die Stelle der festen
Präsentation der Ordnung vier tritt eine beliebige Präsentation `es` einer
Gruppe mit dem Profil `[d]`. Die Projektion auf die ersten `d` Bits erfasst
dann genau den Quotienten nach dem ersten Reihenglied. Gleiche Projektionen
der ursprünglichen Erzeuger genügen daher, um zwei Markierungen durch
Verschiebungen mit Kernwörtern zu verbinden.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Die Länge einer Präsentation ist die Summe des Profils. -/
theorem Presents.length_eq_sum_of_shape {G : Type} [Group G] {p : List ℕ} {ss : Code}
    {xs : List G} (hp : Presents ss xs) (hg : HasShape G p) :
    ss.length = p.sum := by
  have hc := hg 0
  rw [series_zero, Subgroup.card_top, hp.card, List.drop_zero] at hc
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hc

/-- Bei einem einstufigen Profil ist das erste Reihenglied trivial. -/
theorem series_one_eq_bot_of_shape {E : Type} [Group E] {d : ℕ}
    (hE : HasShape E [d]) : series E 1 = ⊥ :=
  Subgroup.card_eq_one.mp ((hE 1).trans (by simp))

/-- Die Erzeuger ab Position `d` liegen im ersten Reihenglied, sofern die
Projektion auf die ersten `d` Bits eine Abbildung auf eine Gruppe mit dem
Profil `[d]` ist. -/
theorem Presents.layer_firstMany {G E : Type} [Group G] [Group E] {p : List ℕ} {d : ℕ}
    {ss es : Code} {xs : List G} {us : List E}
    (hp : Presents ss xs) (hg : HasShape G (d :: p))
    (hq : Presents es us) (hE : HasShape E [d])
    (hm : isMap ss es (Mark.ident d ++ List.replicate (ss.length - d) 0) = true) :
    ∀ x ∈ xs.drop d, x ∈ series G 1 := by
  have : Finite G := hp.finite
  -- Die Länge von `es` ist `d`; danach wird `d` überall ersetzt.
  have hd : es.length = d := by
    have h := hq.length_eq_sum_of_shape hE
    simpa using h
  subst hd
  have hl : ss.length = es.length + p.sum := by
    have h := hp.length_eq_sum_of_shape hg
    rwa [List.sum_cons] at h
  have ht : ss.length = es.length + (ss.length - es.length) := by omega
  obtain ⟨π, hπ, hk, _, htail⟩ := hq.layer_projection hp ht hm
  -- Das erste Reihenglied wird auf das triviale erste Reihenglied abgebildet.
  have hle : series G 1 ≤ π.ker :=
    (Subgroup.map_eq_bot_iff _).mp
      ((series_map π hπ 1).trans (series_one_eq_bot_of_shape hE))
  -- Beide Untergruppen haben dieselbe Ordnung.
  have heq : Nat.card (series G 1) = Nat.card π.ker := by
    rw [hg 1, hk, hl, Nat.add_sub_cancel_left]
    rfl
  rw [Subgroup.eq_of_le_of_card_ge hle heq.symm.le]
  intro x hx
  exact (htail x).mpr (exists_word_eq_of_mem_gens _ hx)

end Gruppen2048.PC

namespace Gruppen2048.PC.Mark

/-- Zwei Markierungen mit gleicher Projektion der ursprünglichen Erzeuger
sind durch Verschiebungen der ersten `d` Erzeuger verbunden. -/
theorem reach_layer_kernelMany {G H : Type} [Group G] [Group H]
    {rs ss es : Code} {xs ys : List G} {ws : List H} {p : List ℕ} {k d : ℕ}
    (hp : Presents rs ws) (hh : HasShape H (d::p)) (hg : HasShape G ((d::p) ++ [k]))
    (hx : Presents ss xs) (hy : Presents ss ys) (hn : d ≤ rs.length)
    (hl : ss.length = rs.length + k)
    (hm : isMap ss rs (ident rs.length ++ List.replicate k 0) = true)
    (helem : ∃ (E : Type) (_ : Group E) (us : List E), Presents es us ∧ HasShape E [d])
    (hf : isMap ss es (ident d ++ List.replicate (ss.length-d) 0) = true)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2^k)
    (he : (xs.take rs.length).map π = (ys.take rs.length).map π) :
    Reach (layerShiftsMany d rs.length k) xs ys := by
  have : Finite G := hx.finite
  obtain ⟨E, _, us, hq, hE⟩ := helem
  have hker := hg.layer_ker_eq hh π hπ hk
  -- Die zusätzlichen Erzeuger liegen in beiden Markierungen im Kern.
  have hxπ := (hp.layer_mark hx hl hm hg hh π hπ hk).2
  have hyπ := (hp.layer_mark hy hl hm hg hh π hπ hk).2
  have hmap : xs.map π = ys.map π := by
    have eq := congrArg₂ (fun us vs : List H => us ++ vs) he (hxπ.trans hyπ.symm)
    rwa [← List.map_append, ← List.map_append, List.take_append_drop,
      List.take_append_drop] at eq
  -- Das Endstück ab Position `d` bleibt fest.
  have hfirst : ∀ x ∈ xs.drop d, x ∈ series G 1 :=
    hx.layer_firstMany (p := p ++ [k]) (d := d) hg hq hE hf
  have ht := hx.tail_eq_of_projection hy hg π hker hmap d hfirst
  have lx := hx.rels.length.trans hl
  have ly := hy.rels.length.trans hl
  apply reach_layerShiftsMany hn lx ly ht
  intro i
  have hid : i.val < d := i.isLt
  have hix : i.val < xs.length := by omega
  have hiy : i.val < ys.length := by omega
  have hi : i.val < (xs.map π).length := by
    rw [List.length_map]
    exact hix
  have heq := getElem_congr_coll (i := i.val) (w := hi) hmap
  rw [List.getElem_map, List.getElem_map] at heq
  -- Der Unterschied der beiden Erzeuger liegt im Kern und ist ein Kernwort.
  have hd : ys[i.val] * xs[i.val]⁻¹ ∈ series G (d::p).length := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨a, ha⟩ := (hp.layer_tail hh hx hg hl hm _).mp hd
  exact ⟨a, mul_inv_eq_iff_eq_mul.mp ha⟩

end Gruppen2048.PC.Mark
