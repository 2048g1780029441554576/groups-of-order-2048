module

public import Gruppen2048.PcLayerShifts

/-!
# Verschiebungen beliebig vieler Anfangserzeuger um ein Endstück

Jeder einzelne Zug multipliziert einen der ersten `d` Erzeuger von links mit
einem Erzeuger des Endstücks ab Position `n`. Wegen `d ≤ n` bleibt das Endstück
dabei unverändert. Durch Verkettung solcher Züge lässt sich jeder der ersten
`d` Erzeuger unabhängig um ein beliebiges Bitwort des Endstücks verschieben.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Züge, die den Erzeuger `i < d` von links mit dem Erzeuger `n + j`
multiplizieren und alle übrigen Erzeuger festlassen. -/
def layerShiftsMany (d n k : ℕ) : Moves :=
  (List.range d).flatMap fun i => (List.range k).map fun j =>
    (ident (n+k)).set i (2 ^ i + 2 ^ (n + j))

section Hilfssaetze

variable {G : Type}

/-! ### Hilfssätze über Listen -/

/-- Gleiche Indizes liefern gleiche Einträge. -/
private theorem many_idx (xs : List G) {i m : ℕ} (e : i = m)
    (h₁ : i < xs.length) (h₂ : m < xs.length) : xs[i] = xs[m] := by
  subst e
  rfl

/-- An der ersetzten Stelle steht der neue Eintrag. -/
private theorem many_set_at (xs : List G) {i m : ℕ} (y : G) (e : m = i)
    (h : m < (xs.set i y).length) : (xs.set i y)[m] = y := by
  subst e
  rw [List.getElem_set_self]

/-- Das Ersetzen eines Eintrags durch sich selbst ändert nichts. -/
private theorem many_set_self (xs : List G) {i : ℕ} (h : i < xs.length) :
    xs.set i (xs[i]'h) = xs := by
  apply List.ext_getElem
  · rw [List.length_set]
  intro j h₁ h₂
  by_cases hij : i = j
  · subst hij
    rw [List.getElem_set_self]
  · rw [List.getElem_set_ne hij]

/-- Eine Änderung vor der Position `n` lässt das Endstück ab `n` fest. -/
private theorem many_drop_set (xs : List G) {i n : ℕ} (x : G) (h : i < n) :
    (xs.set i x).drop n = xs.drop n := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_drop, List.length_set]
  intro j h₁ h₂
  have hne : i ≠ n + j := by omega
  rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne hne]

/-- Gleiche Endstücke haben gleiche Einträge. -/
private theorem many_tail_eq {xs ys : List G} {r m : ℕ}
    (ht : xs.drop r = ys.drop r) (hr : r ≤ m)
    (h₁ : m < xs.length) (h₂ : m < ys.length) : xs[m] = ys[m] := by
  obtain ⟨j, rfl⟩ : ∃ j, m = r + j := ⟨m - r, by omega⟩
  have q : (xs.drop r)[j]? = (ys.drop r)[j]? := by rw [ht]
  rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂] at q
  exact Option.some.inj q

/-! ### Hilfssätze über Bitwörter -/

variable [Group G]

/-- Bei zwei gesetzten Bits steht der Erzeuger mit dem größeren Index links. -/
private theorem many_two_bits (xs : List G) {i j : ℕ} (hi : i < j)
    (hj : j < xs.length) :
    word xs (2 ^ i + 2 ^ j) = xs[j] * xs[i]'(by omega) := by
  have hp : (2 : ℕ) ^ i < 2 ^ j := Nat.pow_lt_pow_right (by decide) hi
  have len := List.length_take_of_le hj.le
  have split := word_append (xs.take j) (xs.drop j) (2 ^ i + 2 ^ j)
  rw [List.take_append_drop, len, Nat.shiftRight_eq_div_pow,
    Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hp] at split
  have low := word_mod (xs.take j) (2 ^ i + 2 ^ j)
  rw [len, Nat.add_mod_right, Nat.mod_eq_of_lt hp] at low
  have high : word (xs.drop j) 1 = xs[j] := by
    rw [show 1 = (2:ℕ)^0 from rfl, word_single _ 0 (by rw [List.length_drop]; omega),
      List.getElem_drop]
    rfl
  rw [split, high, ← low, word_single _ i (by omega), List.getElem_take]

/-- Die identische Bilderliste liefert die Erzeugerliste zurück. -/
private theorem many_ident_eq (xs : List G) {n : ℕ} (hl : xs.length = n) :
    (ident n).map (word xs) = xs := by
  rw [ident, List.map_map]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hl]
  intro i h₁ h₂
  rw [List.getElem_map, List.getElem_range, Function.comp_apply, word_single xs i h₂]

/-- Aus den einzelnen Linksmultiplikationen entstehen alle Bitwörter. -/
private theorem many_lift {gs : Moves} (f : G → List G) (zs : List G)
    (step : ∀ z ∈ zs, ∀ x, Reach gs (f x) (f (z * x))) (a : ℕ) (x : G) :
    Reach gs (f x) (f (word zs a * x)) := by
  induction zs generalizing a x with
  | nil => simp only [word, one_mul]; exact .refl
  | cons z zs ih =>
    rw [List.forall_mem_cons] at step
    rw [word]
    split
    · rw [mul_assoc]
      exact (step.1 x).trans (ih step.2 _ _)
    · exact ih step.2 _ _

/-! ### Verschieben eines einzelnen Erzeugers -/

/-- Ein einzelner Zug multipliziert den Eintrag `i` mit einem Element des Endstücks. -/
private theorem many_step {d n k : ℕ} (hn : d ≤ n) {xs : List G}
    (hl : xs.length = n + k) {i : ℕ} (hi : i < d) (z : G) (hz : z ∈ xs.drop n) :
    Reach (layerShiftsMany d n k) xs (xs.set i (z * xs[i]'(by omega))) := by
  obtain ⟨j, hj, hz'⟩ := List.mem_iff_getElem.mp hz
  have hjk : j < k := by
    rw [List.length_drop, hl] at hj
    omega
  have hj' : n + j < xs.length := by omega
  have hij : i < n + j := by omega
  have hix : i < xs.length := by omega
  have he : xs[n + j]'hj' = z := by
    rw [List.getElem_drop] at hz'
    exact hz'
  have hw : word xs (2 ^ i + 2 ^ (n + j)) = z * xs[i]'hix := by
    rw [many_two_bits xs hij hj', he]
  have hm : (ident (n+k)).set i (2 ^ i + 2 ^ (n + j)) ∈ layerShiftsMany d n k := by
    unfold layerShiftsMany
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j, List.mem_range.mpr hjk, rfl⟩⟩
  have hs : substW xs ((ident (n+k)).set i (2 ^ i + 2 ^ (n + j))) =
      xs.set i (z * xs[i]'hix) := by
    rw [substW, List.map_set, many_ident_eq xs hl, hw]
  rw [← hs]
  exact Reach.single hm

/-- Der Eintrag `i` lässt sich um jedes Bitwort des Endstücks verschieben. -/
private theorem many_reach_word {d n k : ℕ} (hn : d ≤ n) {xs : List G}
    (hl : xs.length = n + k) {i : ℕ} (hi : i < d) (a : ℕ) :
    Reach (layerShiftsMany d n k) xs
      (xs.set i (word (xs.drop n) a * xs[i]'(by omega))) := by
  have hin : i < n := by omega
  have hix : i < xs.length := by omega
  have step : ∀ z ∈ xs.drop n, ∀ x : G,
      Reach (layerShiftsMany d n k) (xs.set i x) (xs.set i (z * x)) := by
    intro z hz x
    have hl' : (xs.set i x).length = n + k := by rw [List.length_set, hl]
    have hz' : z ∈ (xs.set i x).drop n := by
      rw [many_drop_set xs x hin]
      exact hz
    have q := many_step hn hl' hi z hz'
    rw [List.getElem_set_self, List.set_set] at q
    exact q
  have q : Reach (layerShiftsMany d n k) (xs.set i (xs[i]'hix))
      (xs.set i (word (xs.drop n) a * xs[i]'hix)) :=
    many_lift (fun t => xs.set i t) (xs.drop n) step a (xs[i]'hix)
  rw [many_set_self xs hix] at q
  exact q

/-! ### Induktion über die Anzahl der geänderten Einträge -/

/-- Stimmen die Listen ab Position `r ≤ d` überein, so genügt es, die ersten
`r` Einträge zu verschieben. Die Zugmenge bleibt während der Induktion fest. -/
private theorem many_prefix {d n k : ℕ} (hn : d ≤ n) (r : ℕ) :
    ∀ (hr : r ≤ d) (xs ys : List G) (hl : xs.length = n + k) (hm : ys.length = n + k)
      (_ : xs.drop r = ys.drop r)
      (_ : ∀ (i : ℕ) (hi : i < r), ∃ a : ℕ, ys[i]'(by omega) =
        word (xs.drop n) a * xs[i]'(by omega)),
      Reach (layerShiftsMany d n k) xs ys := by
  induction r with
  | zero =>
    intro hr xs ys hl hm ht h
    have e : xs = ys := by simpa only [List.drop_zero] using ht
    subst e
    exact .refl
  | succ r ih =>
    intro hr xs ys hl hm ht h
    have hrd : r < d := by omega
    have hrn : r < n := by omega
    have hy : r < ys.length := by omega
    obtain ⟨a, ha⟩ := h r (Nat.lt_succ_self r)
    -- Zuerst wird der Eintrag `r` auf seinen Zielwert gebracht.
    have first : Reach (layerShiftsMany d n k) xs (xs.set r (ys[r]'hy)) := by
      rw [ha]
      exact many_reach_word hn hl hrd a
    have hl' : (xs.set r (ys[r]'hy)).length = n + k := by rw [List.length_set, hl]
    -- Danach stimmen die Listen schon ab Position `r` überein.
    have hd : (xs.set r (ys[r]'hy)).drop r = ys.drop r := by
      apply List.ext_getElem
      · rw [List.length_drop, List.length_drop, List.length_set, hl, hm]
      intro j h₁ h₂
      have hj : r + j < ys.length := by
        rw [List.length_drop] at h₂
        omega
      have hjx : r + j < xs.length := by omega
      rw [List.getElem_drop, List.getElem_drop]
      by_cases hj0 : r + j = r
      · exact (many_set_at xs _ hj0 _).trans (many_idx ys hj0.symm hy hj)
      · have hne : r ≠ r + j := fun e => hj0 e.symm
        have hle : r + 1 ≤ r + j := by omega
        rw [List.getElem_set_ne hne]
        exact many_tail_eq ht hle hjx hj
    refine first.trans (ih (by omega) _ _ hl' hm hd ?_)
    intro i hi
    obtain ⟨b, hb⟩ := h i (by omega)
    refine ⟨b, ?_⟩
    have hri : r ≠ i := by omega
    rw [many_drop_set xs _ hrn, List.getElem_set_ne hri]
    exact hb

end Hilfssaetze

/-- Unterscheiden sich zwei Erzeugerlisten nur in den ersten `d` Einträgen und
dort jeweils um ein Bitwort des Endstücks ab `n`, so verbinden die Züge
`layerShiftsMany d n k` die beiden Listen. -/
theorem reach_layerShiftsMany {G : Type} [Group G] {xs ys : List G} {d n k : ℕ} (hn : d ≤ n)
    (hl : xs.length = n + k) (hm : ys.length = n + k) (ht : xs.drop d = ys.drop d)
    (h : ∀ i : Fin d, ∃ a : ℕ, ys[i.val]'(by omega) =
      word (xs.drop n) a * xs[i.val]'(by omega)) :
    Reach (layerShiftsMany d n k) xs ys :=
  many_prefix hn d (Nat.le_refl d) xs ys hl hm ht (fun i hi => h ⟨i, hi⟩)

end Gruppen2048.PC.Mark
