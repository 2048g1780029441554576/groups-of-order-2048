module

public import Gruppen2048.PcInitial3
public import Gruppen2048.PcMarkNonzero
public import Gruppen2048.PcMarkStage

/-!
# Markierung der elementarabelschen Gruppe auf drei Erzeugern

Zwei Züge erzeugen alle Erzeugerwechsel von `elem3`, sofern eine Liste `ms`
alle Bilderlisten mit trivialem Kern enthält und jede ihrer Bilderlisten durch
diese Züge erreichbar ist. Hier steht nur die allgemeine Reduktion. Die Liste
und ihre Erreichbarkeit werden als Voraussetzungen übergeben.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Zwei Züge für die Erzeugerwechsel bei drei Erzeugern. -/
def gen3 : Moves := [[2,4,1], [3,2,4]]

/-- Die Liste `ms` enthält jede Bilderliste mit trivialem Kern. -/
def valid3 (ms : Moves) : Bool :=
  ((List.range 8).all fun a => (List.range 8).all fun b => (List.range 8).all fun c =>
    !(nonzero elem3 [a,b,c]) || ms.contains [a,b,c])

/-- Eine Liste der Länge drei besteht aus genau drei Einträgen. -/
theorem exists_eq_three {α : Type} {l : List α} (h : l.length = 3) :
    ∃ u v w, l = [u,v,w] := by
  rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨x, l⟩⟩⟩⟩
  · simp only [List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · exact ⟨u, v, w, rfl⟩
  · simp only [List.length_cons] at h; omega

/-- Der boolesche Test liefert die Zugehörigkeit jeder Bilderliste mit
trivialem Kern. -/
theorem mem_of_valid3 {ms : Moves} (hv : valid3 ms = true) {a b c : ℕ}
    (ha : a < 8) (hb : b < 8) (hc : c < 8)
    (hn : nonzero elem3 [a,b,c] = true) : [a,b,c] ∈ ms := by
  unfold valid3 at hv
  have h1 := List.all_eq_true.mp hv a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
  simpa [hn] using h3

/-- Je zwei Präsentationen von `elem3` unterscheiden sich durch das Einsetzen
dreier Bitwörter unterhalb von acht. -/
theorem exists_images3 {G : Type} [Group G] {xs ys : List G}
    (hx : Presents elem3 xs) (hy : Presents elem3 ys) :
    ∃ a b c : ℕ, a < 8 ∧ b < 8 ∧ c < 8 ∧ ys = substW xs [a,b,c] := by
  have he : elem3.length = 3 := rfl
  have hp : 2 ^ elem3.length = 8 := by simp [elem3]
  have hl : ys.length = 3 := by
    have h := hy.rels.length
    omega
  obtain ⟨u, v, w, rfl⟩ := exists_eq_three hl
  -- Jeder der drei Erzeuger ist ein Normalwort in `xs`.
  obtain ⟨i, hi⟩ := hx.bij.2 u
  obtain ⟨j, hj⟩ := hx.bij.2 v
  obtain ⟨k, hk⟩ := hx.bij.2 w
  have hi' : word xs i.val = u := hi
  have hj' : word xs j.val = v := hj
  have hk' : word xs k.val = w := hk
  refine ⟨i.val, j.val, k.val, lt_of_lt_of_eq i.isLt hp,
    lt_of_lt_of_eq j.isLt hp, lt_of_lt_of_eq k.isLt hp, ?_⟩
  change [u,v,w] = [word xs i.val, word xs j.val, word xs k.val]
  rw [hi', hj', hk']

/-- Enthält `ms` alle Bilderlisten mit trivialem Kern und ist jede davon durch
`gen3` erreichbar, so ist `elem3` mit den Zügen `gen3` vollständig markiert. -/
theorem mark3_of_moves {ms : Moves} (hv : valid3 ms = true)
    (hr : ∀ {G : Type} [Group G] {xs : List G}, Presents elem3 xs →
      ∀ a ∈ ms, Reach gen3 xs (substW xs a)) : Marked [3] elem3 gen3 where
  bound := elem3_bounded
  sound := initialStage3.sound _ List.mem_cons_self
  full := by
    intro G _ xs ys hx hy
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := exists_images3 hx hy
    -- Da auch die eingesetzten Wörter `elem3` präsentieren, ist der Kern trivial.
    have hn : nonzero elem3 [a,b,c] = true := nonzero_of_presents hx hy rfl
    exact hr hx _ (mem_of_valid3 hv ha hb hc hn)

end Gruppen2048.PC.Mark
