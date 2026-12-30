module

public import Gruppen2048.PcTerminalFast
public import Gruppen2048.PcMarkWords

/-!
# Direkter Test auf zentrale Erzeuger mit trivialem Quadrat

Statt alle Produkte mit dem i-ten Erzeuger auszurechnen, werden nur die
Relationen des Codes gelesen: Die Quadratregel des Erzeugers muss trivial
sein, er muss auf dem Rest trivial operieren, und alle davor stehenden
Erzeuger müssen ihn festlassen.
-/

@[expose] public section

namespace Gruppen2048.PC

open Mark

/-- Der i-te Erzeuger hat Quadrat eins und ist zentral, abgelesen an den
Relationen. -/
def directTerminal : Code → ℕ → Bool
  | [], _ => false
  | r :: rs, 0 => r.sq == 0 && r.images == ident rs.length
  | r :: rs, i+1 => directTerminal rs i && r.images[i]! == 2^i

/-- Das leere Bitwort hat den Wert eins. -/
private theorem dt_word_zero {G : Type} [Group G] (xs : List G) : word xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [word, ih]

/-- Die Bilder der identischen Substitution sind beschränkt. -/
private theorem dt_ident_lt (n : ℕ) : ∀ b ∈ ident n, b < 2 ^ n := by
  intro b hb
  simp only [ident, List.mem_map, List.mem_range] at hb
  obtain ⟨j, hj, rfl⟩ := hb
  exact Nat.pow_lt_pow_right (by decide) hj

/-- Lässt eine Abbildung eine Liste fest, so auch jedes ihrer Elemente. -/
private theorem dt_map_eq_self {α : Type} {f : α → α} {l : List α}
    (h : l.map f = l) : ∀ y ∈ l, f y = y := by
  induction l with
  | nil =>
    intro y hy
    simp at hy
  | cons a l ih =>
    rw [List.map_cons, List.cons.injEq] at h
    intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · rw [hy]
      exact h.1
    · exact ih h.2 y hy

/-- Der vorderste Erzeuger vertauscht genau dann mit allen folgenden, wenn
seine Bilderliste die identische ist. -/
private theorem dt_images_ident {G : Type} [Group G] {r : Row} {rs : Code}
    {x : G} {xs : List G} (hr : Relations rs xs) (ht : UniqueWords rs xs)
    (hbi : ∀ v ∈ r.images, v < 2 ^ rs.length)
    (hc : xs.map (fun y => x * y * x⁻¹) = r.images.map (word xs)) :
    (∀ y ∈ xs, y * x = x * y) ↔ r.images = ident rs.length := by
  have hid : List.map (word xs) (ident rs.length) = xs := substW_ident hr
  constructor
  · intro h
    have hm : xs.map (fun y => x * y * x⁻¹) = xs.map id := by
      apply List.map_congr_left
      intro y hy
      change x * y * x⁻¹ = y
      rw [← h y hy, mul_inv_cancel_right]
    rw [List.map_id] at hm
    exact ht.lists hbi (dt_ident_lt _) (hc.symm.trans (hm.trans hid.symm))
  · intro h y hy
    have hm : xs.map (fun y => x * y * x⁻¹) = xs :=
      hc.trans ((congrArg (List.map (word xs)) h).trans hid)
    have hy' : x * y * x⁻¹ = y := dt_map_eq_self hm y hy
    exact (mul_inv_eq_iff_eq_mul.mp hy').symm

/-- Der vorderste Erzeuger vertauscht genau dann mit dem i-ten Erzeuger des
Rests, wenn das i-te Bild das zugehörige Einzelbit ist. -/
private theorem dt_image_single {G : Type} [Group G] {r : Row} {rs : Code}
    {x : G} {xs : List G} (ht : UniqueWords rs xs)
    (hbi : ∀ v ∈ r.images, v < 2 ^ rs.length)
    (hc : xs.map (fun y => x * y * x⁻¹) = r.images.map (word xs))
    (i : ℕ) (hi : i < rs.length) (hix : i < xs.length) (hil : i < r.images.length) :
    x * word xs (2^i) = word xs (2^i) * x ↔ r.images[i]! = 2^i := by
  have hpow : 2 ^ i < 2 ^ rs.length := Nat.pow_lt_pow_right (by decide) hi
  have hget : r.images[i]! = r.images[i] := by
    first
      | exact getElem!_pos r.images i hil
      | simp [hil]
  have hgi : x * xs[i] * x⁻¹ = word xs r.images[i] := by
    have h := congrArg (fun l : List G => l[i]?) hc
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hix,
      List.getElem?_eq_getElem hil, Option.map_some, Option.some.injEq] using h
  rw [hget]
  constructor
  · intro h
    refine ht (hbi _ (List.getElem_mem hil)) hpow ?_
    rw [← hgi, ← word_single xs i hix, h, mul_inv_cancel_right]
  · intro h
    have he : x * word xs (2^i) * x⁻¹ = word xs (2^i) := by
      rw [word_single xs i hix, hgi, h, word_single xs i hix]
    exact mul_inv_eq_iff_eq_mul.mp he

/-- Der direkte Test erkennt genau die Erzeuger mit Quadrat eins, die mit
allen Erzeugern vertauschen. -/
theorem directTerminal_spec {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    (i : ℕ) (hi : i < rs.length) :
    directTerminal rs i = true ↔ word xs (2^i) ^ 2 = 1 ∧
      ∀ y ∈ xs, y * word xs (2^i) = word xs (2^i) * y := by
  induction xs generalizing rs i with
  | nil =>
    have hl := hp.length
    rw [List.length_nil] at hl
    exact absurd hi (by rw [← hl]; exact Nat.not_lt_zero _)
  | cons x xs ih =>
    cases rs with
    | nil => exact absurd hi (Nat.not_lt_zero _)
    | cons r rs =>
      have ht : UniqueWords rs xs := hu.tail
      obtain ⟨hr, hs, hc⟩ : Relations rs xs ∧ x ^ 2 = word xs r.sq ∧
        xs.map (fun y => x * y * x⁻¹) = r.images.map (word xs) := hp
      obtain ⟨hbt, hbl, hbs, hbi⟩ : Bounded rs ∧ r.images.length = rs.length ∧
        r.sq < 2 ^ rs.length ∧ ∀ v ∈ r.images, v < 2 ^ rs.length := hb
      cases i with
      | zero =>
        -- Der getestete Erzeuger steht ganz vorne.
        have hw : word (x :: xs) (2^0) = x :=
          (word_single (x :: xs) 0 (by simp)).trans (by simp)
        have hd : directTerminal (r :: rs) 0 = true ↔
            r.sq = 0 ∧ r.images = ident rs.length := by
          simp only [directTerminal, Bool.and_eq_true, beq_iff_eq]
        have hsq : x ^ 2 = 1 ↔ r.sq = 0 := by
          rw [hs]
          constructor
          · intro h
            exact ht hbs (Nat.two_pow_pos _) (h.trans (dt_word_zero xs).symm)
          · intro h
            rw [h]
            exact dt_word_zero xs
        have hcomm := dt_images_ident hr ht hbi hc
        rw [hd, hw, List.forall_mem_cons]
        exact ⟨fun h => ⟨hsq.mpr h.1, rfl, hcomm.mpr h.2⟩,
          fun h => ⟨hsq.mp h.1, hcomm.mp h.2.2⟩⟩
      | succ i =>
        -- Der getestete Erzeuger liegt im Rest der Folge.
        have hi' : i < rs.length := Nat.lt_of_succ_lt_succ hi
        have hix : i < xs.length := by
          rw [hr.length]
          exact hi'
        have hil : i < r.images.length := by
          rw [hbl]
          exact hi'
        have hix' : i + 1 < (x :: xs).length := Nat.succ_lt_succ hix
        have hW : word (x :: xs) (2^(i+1)) = word xs (2^i) := by
          rw [word_single (x :: xs) (i+1) hix', word_single xs i hix,
            List.getElem_cons_succ]
        have hd : directTerminal (r :: rs) (i+1) = true ↔
            directTerminal rs i = true ∧ r.images[i]! = 2^i := by
          simp only [directTerminal, Bool.and_eq_true, beq_iff_eq]
        have hxc := dt_image_single ht hbi hc i hi' hix hil
        rw [hd, hW, List.forall_mem_cons, ih hr ht hbt i hi']
        exact ⟨fun h => ⟨h.1.1, hxc.mpr h.2, h.1.2⟩,
          fun h => ⟨⟨h.1, h.2.2⟩, hxc.mp h.2.1⟩⟩

/-- Für Präsentationen stimmt der direkte Test mit dem Test über Produkte
überein. -/
theorem Presents.directTerminal_eq {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) (hb : Bounded rs) (i : ℕ) (hi : i < rs.length) :
    terminal rs i = directTerminal rs i := by
  apply Bool.eq_iff_iff.mpr
  exact (hp.terminal_iff hb i hi).trans
    ((and_congr_right fun _ => hp.mem_center_iff _).trans
      (directTerminal_spec hp.rels hp.unique hb i hi).symm)

end Gruppen2048.PC
