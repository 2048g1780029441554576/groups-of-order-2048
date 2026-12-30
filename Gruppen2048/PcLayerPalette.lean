module

public import Gruppen2048.PcColourBound
public import Gruppen2048.PcLayerBasisCount
public import Gruppen2048.PcLayerZero

/-!
# Abdeckung durch kleine Listen von Basen

Wir färben die zulässigen Masken so, dass zwei verschiedene Masken
derselben Farbe keine zulässige Summe haben. Jeder Unterraum mit der
gewünschten Dimension trifft dann jede Farbe höchstens einmal. Gibt es
genau so viele Farben wie nichtleere Teilsummen, so muss jede Farbe
getroffen werden. Die Auswahl der Farben einer Basis darf in einem
Zertifikat stehen. Ihre Eignung wird später für jede Auswahl geprüft.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Nur Masken, deren zugehörige Erweiterung die Reihe verlängert. -/
def viable (rs : Code) (test : Code → ℕ → Bool) : List ℕ :=
  (normalBits rs).filter (test rs)

structure Palette where
  mask : ℕ
  colours : List ℕ
  select : List ℕ

namespace Palette

def colour (p : Palette) (a : ℕ) := a &&& p.mask

def check (p : Palette) (k : ℕ) (vs : List ℕ) : Bool :=
  decide (p.colours.length + 1 ≤ 2 ^ k) &&
  p.select.all (fun c => p.colours.contains c) &&
  vs.all (fun x => p.colours.contains (p.colour x) &&
    vs.all (fun y => x == y || p.colour x != p.colour y || !(vs.contains (x ^^^ y))))

/-- Die kleinen Farbklassen werden durch Einfügen sortiert. -/
def put (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs => if a ≤ x then a :: x :: xs else x :: put a xs

def ordered : List ℕ → List ℕ
  | [] => []
  | x :: xs => put x (ordered xs)

theorem mem_put (a b : ℕ) (xs : List ℕ) : b ∈ put a xs ↔ b = a ∨ b ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons x xs ih =>
    rw [put]
    split <;> simp only [List.mem_cons,ih]
    exact or_left_comm

theorem mem_ordered (a : ℕ) (xs : List ℕ) : a ∈ ordered xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [ordered,mem_put,ih,List.mem_cons]

def choices (p : Palette) (k : ℕ) (vs : List ℕ) : List (List ℕ) :=
  if p.colours.length + 1 < 2 ^ k then []
  else paletteChoices (p.select.map fun i => ordered (vs.filter (fun x => p.colour x == i)))

theorem cover {p : Palette} {k : ℕ} {vs : List ℕ} (h : p.check k vs = true)
    (b : Fin k → ℕ) (hn : 0 ∉ maskLines b) (hs : ∀ a ∈ maskLines b, a ∈ vs) :
    ∃ ys ∈ p.choices k vs, ∀ y ∈ ys, y ∈ maskLines b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true] at h
  obtain ⟨⟨hc,hi⟩,hv⟩ := h
  have he (x : ℕ) (hx : x ∈ vs) := (hv x hx).1
  have hinj : ∀ x ∈ maskLines b, ∀ y ∈ maskLines b, p.colour x = p.colour y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    rcases (hv x (hs x hx)).2 y (hs y hy) with (h | h) | h
    · exact hne h
    · exact h hxy
    · exact h (hs _ (maskLines_xor hx hy hne))
  obtain ⟨hle,hsurj⟩ := colour_bound _ _ _ p.colour (maskLines_nodup hn) hs he hinj
  have hl := maskLines_length b
  rw [choices, ite_eq_right (by omega)]
  apply palette_select
  intro s hmem
  obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hmem
  obtain ⟨x,hx,heq⟩ := hsurj (by omega) c (hi c hc')
  refine ⟨x,?_,hx⟩
  rw [mem_ordered]
  exact List.mem_filter.mpr ⟨hs x hx,beq_iff_eq.mpr heq⟩

end Palette

theorem combos_subset {s t : List ℕ} (hs : ∀ x ∈ s, x ∈ (combos t).tail) :
    ∀ x ∈ combos s, x ∈ combos t := by
  induction s with
  | nil =>
    intro x hx
    obtain rfl : x = 0 := List.mem_singleton.mp hx
    rw [combos_eq_zero_cons_tail]
    exact List.mem_cons_self
  | cons a s ih =>
    rw [List.forall_mem_cons] at hs
    intro x hx
    rcases (mem_combos_cons a s x).mp hx with h | ⟨y,hy,rfl⟩
    · exact ih hs.2 x h
    · exact combos_xor (List.mem_of_mem_tail hs.1) (ih hs.2 y hy)

theorem tail_combos_subset {s t : List ℕ} (hs : ∀ x ∈ s, x ∈ (combos t).tail)
    (hz : 0 ∉ (combos s).tail) : ∀ x ∈ (combos s).tail, x ∈ (combos t).tail := by
  intro x hx
  have h := combos_subset hs x (List.mem_of_mem_tail hx)
  rw [combos_eq_zero_cons_tail, List.mem_cons] at h
  exact h.resolve_left fun he => hz (he ▸ hx)

variable {G H : Type} [Group G] [Group H] [Finite G] {φ : G →* H}
  {rs : Code} {xs : List H} {k : ℕ} {b : Fin k → ℕ}
  {p : List ℕ} {test : Code → ℕ → Bool}

theorem MaskModel.selection (hb : MaskModel φ rs xs b)
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p test rs) (hn : ∀ i, b i ∈ normalBits rs)
    (hg : HasShape G (p ++ [k])) {c : Palette} (hc : c.check k (viable rs test) = true) :
    ∃ ys ∈ c.choices k (viable rs test), ∀ y ∈ ys, y ∈ maskLines b := by
  have ht := List.all_eq_true.mp ((hb.shape_iff hp hh hr).mp hg)
  have hz : 0 ∉ maskLines b := fun h => Bool.false_ne_true
    ((test_zero hp hh hr hpos).symm.trans (ht 0 h))
  exact Palette.cover hc b hz fun x hx =>
    List.mem_filter.mpr ⟨(hb.line hp hr.1 hn hx).1,ht x hx⟩

end Gruppen2048.PC
