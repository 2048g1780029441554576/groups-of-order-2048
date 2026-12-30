module

public import Gruppen2048.PcLayerReady
public import Gruppen2048.PcLayerUnmarked

/-!
# Markierte Projektion für eine letzte Schicht beliebiger Dimension

Ist `G` eine Erweiterung von `H` mit verlängertem Profil und Kern der
Ordnung `2 ^ k`, so liegen die letzten `k` Erzeuger jeder passenden
Präsentation von `G` im Kern der gegebenen Projektion. Die Bilder der
übrigen Erzeuger präsentieren `H`. Explizite Kernelemente werden dabei nicht
benötigt. Außerdem ist das Einsetzen von Bitwörtern mit dieser Projektion
verträglich, wenn man die Bitwörter auf die alten Positionen kürzt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Hilfssätze über Wörter -/

/-- Jeder Erzeuger einer Liste ist selbst ein Wort in dieser Liste. -/
theorem exists_word_eq_of_mem_gens {G : Type} [Group G] (vs : List G) {v : G}
    (hv : v ∈ vs) : ∃ i : ℕ, v = word vs i := by
  induction vs with
  | nil => cases hv
  | cons u us ih =>
    rcases List.mem_cons.mp hv with h | h
    · -- Der erste Erzeuger gehört zum Bitwort `1`.
      have h1 : word [u] 1 = u := by simp [word]
      have h2 := word_append [u] us 1
      have hs : 1 >>> [u].length = 0 := by simp
      rw [hs, word_zero, one_mul, h1] at h2
      exact ⟨1, h.trans h2.symm⟩
    · -- Ein späterer Erzeuger entsteht durch Verschieben des Bitworts.
      obtain ⟨i, hi⟩ := ih h
      have hm : (2 * i) % 2 ^ [u].length = 0 := by simp
      have h1 : word [u] (2 * i) = 1 := by
        rw [← word_mod [u] (2 * i), hm, word_zero]
      have hs : (2 * i) >>> [u].length = i := by
        rw [List.length_singleton, Nat.shiftRight_eq_div_pow]
        omega
      have h2 := word_append [u] us (2 * i)
      rw [hs, h1, mul_one] at h2
      exact ⟨2 * i, hi.trans h2.symm⟩

/-- Ein Wort in lauter trivialen Erzeugern ist trivial. -/
theorem word_replicate_one {G : Type} [Group G] (k i : ℕ) :
    word (List.replicate k (1 : G)) i = 1 := by
  have h : word (List.replicate k (1 : G)) i ∈ (⊥ : Subgroup G) := by
    apply word_mem_of_gens
    intro v hv
    exact Subgroup.mem_bot.mpr (List.eq_of_mem_replicate hv)
  exact Subgroup.mem_bot.mp h

/-- Triviale Erzeuger am Ende der Liste dürfen entfallen, wenn das Bitwort
auf die verbleibenden Positionen gekürzt wird. -/
theorem word_append_replicate_one {G : Type} [Group G] (xs : List G) (k i : ℕ) :
    word (xs ++ List.replicate k 1) i = word xs (i % 2 ^ xs.length) := by
  rw [word_append, word_replicate_one, one_mul]
  exact (word_mod xs i).symm

/-! ### Die markierte Projektion -/

/-- In einer Präsentation der Erweiterung `G` präsentieren die Bilder der
ersten Erzeuger unter jeder Projektion mit Kern der Ordnung `2 ^ k` die
Gruppe `H`, und die letzten `k` Erzeuger werden auf die Eins abgebildet. -/
theorem Presents.layer_mark {G H : Type} [Group G] [Group H] [Finite G]
    {rs ss : Code} {xs : List H} {ys : List G} {p : List ℕ} {k : ℕ}
    (hp : Presents rs xs) (hq : Presents ss ys)
    (hlen : ss.length = rs.length + k)
    (hm : isMap ss rs (Mark.ident rs.length ++ List.replicate k 0) = true)
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2 ^ k) :
    Presents rs ((ys.take rs.length).map π) ∧
      (ys.drop rs.length).map π = List.replicate k 1 := by
  -- Die Präsentationen liefern eine zweite Projektion mit bekanntem Kern.
  obtain ⟨π', hπ', hk', hmap, htail⟩ := hp.layer_projection hq hlen hm
  -- Beide Kerne sind das letzte Glied der Reihe von `G`.
  have hker : π'.ker = π.ker :=
    (hg.layer_ker_eq hh π' hπ' hk').trans (hg.layer_ker_eq hh π hπ hk).symm
  -- Der Vergleichsisomorphismus überführt `π'` in `π`.
  obtain ⟨e, he⟩ := exists_mulEquiv_of_ker_eq π' π hπ' hπ hker
  have hlist : xs.map e = (ys.take rs.length).map π := by
    rw [← hmap, List.map_map]
    exact List.map_congr_left (fun x _ => he x)
  have hres := hp.map_equiv e
  rw [hlist] at hres
  have hlength : ys.length = rs.length + k := hq.rels.length.trans hlen
  refine ⟨hres, List.eq_replicate_iff.mpr ⟨?_, ?_⟩⟩
  · rw [List.length_map, List.length_drop, hlength, Nat.add_sub_cancel_left]
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    -- Jeder Erzeuger des Endstücks ist ein Wort im Endstück.
    have hmem : v ∈ π'.ker :=
      (htail v).mpr (exists_word_eq_of_mem_gens (ys.drop rs.length) hv)
    rw [hker] at hmem
    exact MonoidHom.mem_ker.mp hmem

/-! ### Verträglichkeit mit Substitutionen -/

/-- Das Einsetzen einer beliebigen Bilderliste ist mit der Projektion
verträglich: Man kürzt jedes Bitwort auf die ersten `rs.length` Positionen
und setzt die Bilder der ersten Erzeuger ein. -/
theorem Mark.substW_layer_drop {G H : Type} [Group G] [Group H]
    {rs : Code} {ys : List G} {k : ℕ} (π : G →* H)
    (h : Presents rs ((ys.take rs.length).map π) ∧
      (ys.drop rs.length).map π = List.replicate k 1)
    (a : Mark.Images) :
    (Mark.substW ys a).map π =
      Mark.substW ((ys.take rs.length).map π) (a.map (· % 2 ^ rs.length)) := by
  -- Das Bild der Erzeugerliste zerfällt in Anfangsstück und triviales Ende.
  have hsplit : ys.map π =
      (ys.take rs.length).map π ++ List.replicate k 1 := by
    rw [← h.2, ← List.map_append, List.take_append_drop]
  have hl : ((ys.take rs.length).map π).length = rs.length := h.1.rels.length
  rw [Mark.substW_map, hsplit]
  unfold Mark.substW
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  have hw := word_append_replicate_one ((ys.take rs.length).map π) k i
  rw [hl] at hw
  exact hw

end Gruppen2048.PC
