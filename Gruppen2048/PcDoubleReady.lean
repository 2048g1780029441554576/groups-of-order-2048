module

public import Gruppen2048.PcBase32Ready

/-!
# Zwei aufeinanderfolgende Hebungen über einem beliebigen Elternprofil

Die Projektion auf die Ausgangsgruppe verwirft die zwei zuletzt ergänzten
Erzeuger. Ihr Kern hat Ordnung vier, auch wenn keine Präsentation der
Zwischengruppe vorgegeben ist. Bei einer neuen zweidimensionalen Schicht
ist der Kern genau diese Schicht. Die beiden neuen Erzeuger liefern daher
die zwei Positionen für den nächsten Wachstumstest.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G H : Type} [Group G] [Group H] {p : List ℕ} {rs ss : Code}
  {xs : List H} {ys : List G} {a b : G}

/-- Projektion nach zwei Hebungen. Die Reihenfolge b·a im vierten Wort ist
die Reihenfolge im Normalwort und benötigt keine Kommutativität. -/
theorem Presents.project_double (hp : Presents ss (ys ++ [a,b])) (hq : Presents rs xs)
    (hb : Bounded rs) (hl : ∃ t, LiftOf rs t ∧ LiftOf t ss) :
    ∃ π : G →* H, Function.Surjective π ∧ ys.map π = xs ∧ Nat.card π.ker = 4 ∧
      ∀ x : G, π x = 1 ↔ x = 1 ∨ x = a ∨ x = b ∨ x = b * a := by
  obtain ⟨t, h₁, h₂⟩ := hl
  have he : Relations ss (xs ++ [1,1]) := by
    simpa only [List.append_assoc, List.singleton_append] using
      h₂.relations_append_one (h₁.bounded hb) _ (h₁.relations_append_one hb xs hq.rels)
  let π := hp.lift he
  have hm : (ys ++ [a,b]).map π = xs ++ [1,1] := hp.map_lift he
  rw [List.map_append] at hm
  obtain ⟨hmap,hpair⟩ := List.append_inj' hm rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpair
  obtain ⟨ha,hb'⟩ := hpair
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨i,hi⟩ := hq.exists_word_eq x
    exact ⟨word ys i, by rw [← word_map, hmap, hi]⟩
  have hlen : ss.length = rs.length + 1 + 1 := by rw [h₂.length, h₁.length]
  have hy : ys.length = rs.length := by
    simpa using (congrArg List.length hmap).trans hq.rels.length
  have hk : Nat.card π.ker = 4 := by
    have hc := π.ker.card_eq_card_quotient_mul_card_subgroup
    have hev : Nat.card (G ⧸ π.ker) = 2 ^ rs.length :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv).trans hq.card
    rw [hp.card, hev] at hc
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos rs.length)
    rw [← hc, hlen, pow_succ, pow_succ, Nat.mul_assoc]
  refine ⟨π, hπ, hmap, hk, ?_⟩
  have low (i : ℕ) (hi : i < 2 ^ ys.length)
      (h : π (word ys i) = 1) : word ys i = 1 := by
    rw [← word_map, hmap] at h
    rw [hy] at hi
    rw [hq.eq_zero_of_word_eq_one hi h, word_zero]
  have mid (i : ℕ) (hi : i < 2 ^ (ys ++ [a]).length)
      (h : π (word (ys ++ [a]) i) = 1) :
      word (ys ++ [a]) i = 1 ∨ word (ys ++ [a]) i = a := by
    rw [List.length_append, List.length_singleton] at hi
    obtain ⟨j,hj,hj'⟩ := exists_low_word ys a i hi
    rcases hj' with hj' | hj'
    · rw [hj'] at h
      exact Or.inl (hj'.trans (low j hj h))
    · rw [hj', map_mul, ha, one_mul] at h
      exact Or.inr (by rw [hj', low j hj h, mul_one])
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hp.bij.2 x
    have hi' : word ((ys ++ [a]) ++ [b]) i.val = x := by
      rw [List.append_assoc]; exact hi
    have hlt : i.val < 2 ^ ((ys ++ [a]).length + 1) := by
      rw [List.length_append, List.length_singleton, hy, ← hlen]
      exact i.isLt
    obtain ⟨j,hj,hj'⟩ := exists_low_word (ys ++ [a]) b i.val hlt
    rw [hi'] at hj'
    rcases hj' with hj' | hj'
    · rw [hj'] at hx ⊢
      rcases mid j hj hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [hj', map_mul, hb', one_mul] at hx
      rcases mid j hj hx with h | h
      · exact Or.inr (Or.inr (Or.inl (by rw [hj', h, mul_one])))
      · exact Or.inr (Or.inr (Or.inr (by rw [hj', h])))
  · rintro (rfl | rfl | rfl | rfl) <;> simp [ha, hb']

/-- Im Profil mit letzter Schicht der Dimension zwei sind die beiden
letzten Erzeuger eine Basis dieser Schicht. -/
theorem Presents.double_pair (hp : Presents ss (ys ++ [a,b]))
    (hh : HasShape H p) (hc : HasCode H rs) (hb : Bounded rs)
    (hl : ∃ t, LiftOf rs t ∧ LiftOf t ss) (hg : HasShape G (p ++ [2])) :
    ∀ x : G, x ∈ series G p.length ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have : Finite G := hp.finite
  obtain ⟨xs, hq⟩ := hc
  obtain ⟨π, hπ, _, hk, hm⟩ := hp.project_double hq hb hl
  have hle : series G p.length ≤ π.ker := (Subgroup.map_eq_bot_iff _).mp
    ((series_map π hπ p.length).trans (hh.series_eq_bot le_rfl))
  have he : series G p.length = π.ker :=
    Subgroup.eq_of_le_of_card_ge hle (hk.trans hg.last_two.1.symm).le
  have ha : a ∈ series G p.length := he.symm ▸
    (show a ∈ π.ker from (hm a).mpr (Or.inr (Or.inl rfl)))
  have hcomm : b * a = a * b :=
    Subgroup.mem_center_iff.mp (((series_succ_eq_bot_iff _).mp hg.last_two.2).2 ha) b
  intro x
  rw [he, MonoidHom.mem_ker, hm, hcomm]

/-- Vollständiger Test für die nächste eindimensionale Erweiterung
unabhängig von der Länge der Ausgangspräsentation. -/
theorem double_ready (hh : HasShape H p) (hc : HasCode H rs) (hb : Bounded rs)
    (hl : ∃ t, LiftOf rs t ∧ LiftOf t ss) (hg : HasShape G (p ++ [2])) (hp : HasCode G ss) :
    Ready (p ++ [2]) (growsPair rs.length (rs.length+1)) ss := by
  obtain ⟨t, h₁, h₂⟩ := hl
  have hlen : ss.length = rs.length + 1 + 1 := by rw [h₂.length, h₁.length]
  have hs : Bounded ss := h₂.bounded (h₁.bounded hb)
  obtain ⟨ws, hp⟩ := hp
  have hw := hp.rels.length.trans hlen
  obtain ⟨us,b,rfl⟩ := exists_eq_append_singleton ws (by intro h; simp [h] at hw)
  rw [List.length_append, List.length_singleton, Nat.succ.injEq] at hw
  obtain ⟨ys,a,rfl⟩ := exists_eq_append_singleton us (by intro h; simp [h] at hw)
  rw [List.length_append, List.length_singleton, Nat.succ.injEq] at hw
  rw [List.append_assoc, List.singleton_append] at hp
  have hi : rs.length < (ys ++ [a,b]).length := by simp [hw]
  have hj : rs.length + 1 < (ys ++ [a,b]).length := by simp [hw]
  have ha : (ys ++ [a,b])[rs.length] = a := by
    rw [List.getElem_append_right hw.le]
    simp [hw]
  have hb' : (ys ++ [a,b])[rs.length+1] = b := by
    rw [List.getElem_append_right (by omega)]
    simp [hw]
  have pair := hp.double_pair hh hc hb ⟨t,h₁,h₂⟩ hg
  refine ⟨hs, ?_⟩
  intro K _ bits zs z hq
  have h := hp.growsPair_iff hg (k := p.length) (by simp) hi hj
    (by rw [ha, hb']; exact pair) hs hq
  exact ⟨h, fun ht => hp.lift_last hg hs hq (h.mpr ht)⟩

end Gruppen2048.PC
