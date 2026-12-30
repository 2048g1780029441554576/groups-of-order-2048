module

public import Gruppen2048.PcEnumeration

/-!
# Erreichbarkeit von Präsentationen unter Substitutionen

Eine Bilderliste `a` ordnet jedem Erzeuger ein Bitwort zu und wirkt durch
Einsetzen auf Erzeugerlisten. Wir zeigen, dass diese Wirkung mit der berechneten
Verkettung, mit Homomorphismen und mit dem Weglassen eines trivialen letzten
Erzeugers verträglich ist. Geprüfte Bilderlisten überführen Präsentationen in
Präsentationen. Die Relation `Reach` beschreibt die von einer Liste von Zügen
erzeugte Halbgruppe.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

abbrev Images := List ℕ

abbrev Moves := List Images

/-- Einsetzen der Bitwörter `a` in die Erzeugerliste `xs`. -/
def substW {G : Type} [Group G] (xs : List G) (a : Images) := a.map (word xs)

/-- Verkettung zweier Bilderlisten mit der Multiplikation des Codes. -/
def compose (rs : Code) (a b : Images) : Images := b.map (eval (mul rs) a)

/-- Bilderliste der identischen Substitution. -/
def ident (n : ℕ) : Images := (List.range n).map (fun i => 2^i)

/-- Erreichbarkeit durch endlich viele Züge aus `gs`. -/
inductive Reach {G : Type} [Group G] (gs : Moves) (xs : List G) : List G → Prop
  | refl : Reach gs xs xs
  | step {ys : List G} {a : Images} : Reach gs xs ys → a ∈ gs → Reach gs xs (substW ys a)

/-- Die Züge `gs` verbinden je zwei Präsentationen desselben Codes. -/
def Full (rs : Code) (gs : Moves) : Prop :=
  ∀ {G : Type} [Group G] {xs ys : List G}, Presents rs xs → Presents rs ys → Reach gs xs ys

variable {G H : Type} [Group G] [Group H] {rs ss : Code} {xs ys zs : List G}
  {gs hs : Moves}

/-! ### Hilfssätze über Bitwörter -/

private theorem word_cons (x : G) (xs : List G) (n : ℕ) :
    word (x :: xs) n =
      if n.testBit 0 then word xs (n >>> 1) * x else word xs (n >>> 1) := rfl

/-- Jeder Wortwert wird schon von einem Bitwort unterhalb von `2 ^ xs.length`
angenommen, denn höhere Bits werden ignoriert. -/
theorem exists_lt_word (xs : List G) (n : ℕ) :
    ∃ m, m < 2 ^ xs.length ∧ word xs m = word xs n := by
  exact ⟨_, Nat.mod_lt n (Nat.two_pow_pos xs.length), word_mod xs n⟩

/-- Ein trivialer letzter Erzeuger ändert keinen Wortwert. -/
theorem word_snoc_one (us : List G) (n : ℕ) :
    word (us ++ [(1 : G)]) n = word us n := by
  induction us generalizing n with
  | nil =>
    change (if n.testBit 0 then (1 : G) * 1 else 1) = 1
    split <;> simp
  | cons u us ih =>
    rw [List.cons_append, word_cons u (us ++ [1]) n, word_cons u us n, ih]

/-! ### Rechenregeln für Substitutionen -/

/-- Nacheinander ausgeführte Substitutionen entsprechen der Verkettung. -/
theorem substW_comp (h : Relations rs xs) (a b : Images) :
    substW (substW xs a) b = substW xs (compose rs a b) := by
  simp only [substW, compose, List.map_map]
  apply List.map_congr_left
  intro n _
  exact (Relations.word_eval h a n).symm

/-- Die identische Substitution lässt die Erzeuger fest. -/
theorem substW_ident (h : Relations rs xs) : substW xs (ident rs.length) = xs := by
  simp only [substW, ident, List.map_map]
  exact Relations.map_word_two_pow h

/-- Substitutionen vertauschen mit Homomorphismen. -/
theorem substW_map (π : G →* H) (xs : List G) (a : Images) :
    (substW xs a).map π = substW (xs.map π) a := by
  simp only [substW, List.map_map]
  apply List.map_congr_left
  intro n _
  exact (word_map π xs n).symm

/-- Liegt der letzte Erzeuger im Kern, so darf er im Bild entfallen. -/
theorem substW_drop {ys : List G} {z : G} (π : G →* H) (hz : π z = 1) (a : Images) :
    (substW (ys ++ [z]) a).map π = substW (ys.map π) a := by
  rw [substW_map, List.map_append, List.map_cons, List.map_nil, hz]
  unfold substW
  apply List.map_congr_left
  intro n _
  exact word_snoc_one _ n

/-! ### Geprüfte Substitutionen erhalten Präsentationen -/

/-- Kernaussage: Erfüllen die Bilder die Relationen von `ss` und werden die alten
Erzeuger überdeckt, so präsentiert `ss` die Gruppe mit den neuen Erzeugern. -/
theorem presents_substW (hp : Presents rs xs) {a pre : Images}
    (hl : ss.length = rs.length) (hm : isMap ss rs a = true)
    (hc : covers rs a pre = true) : Presents ss (substW xs a) := by
  have hr : Relations ss (substW xs a) := hp.rels.of_isMap hm
  have hpre : pre.map (word (substW xs a)) = xs := hp.rels.of_covers hc
  have hlen : (substW xs a).length = ss.length := by
    have h := Relations.length hr
    omega
  -- Jedes Element ist ein Wort in den neuen Erzeugern
  have hsurj : Function.Surjective
      (fun n : Fin (2 ^ ss.length) => word (substW xs a) n.val) := by
    intro g
    obtain ⟨k, hk⟩ := hp.bij.2 g
    obtain ⟨m, hlt, hw⟩ := exists_lt_word (substW xs a) (eval (mul ss) pre k.val)
    rw [hlen] at hlt
    have h1 : word (substW xs a) (eval (mul ss) pre k.val) = word xs k.val := by
      rw [Relations.word_eval hr, hpre]
    exact ⟨⟨m, hlt⟩, hw.trans (h1.trans hk)⟩
  -- Gleiche Anzahl: Surjektivität liefert Injektivität
  have hfin : Fin (2 ^ ss.length) = Fin (2 ^ rs.length) := by rw [hl]
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ ss.length) ≃ G) :=
    ⟨(Equiv.cast hfin).trans hp.indexEquiv⟩
  have hcomp : Function.Surjective
      (e.symm ∘ fun n : Fin (2 ^ ss.length) => word (substW xs a) n.val) :=
    e.symm.surjective.comp hsurj
  have hinj : Function.Injective
      (e.symm ∘ fun n : Fin (2 ^ ss.length) => word (substW xs a) n.val) :=
    Finite.injective_iff_surjective.mpr hcomp
  exact { rels := hr, bij := ⟨hinj.of_comp, hsurj⟩ }

/-! ### Erreichbarkeit -/

/-- Erreichbarkeit ist transitiv. -/
theorem Reach.trans (h : Reach gs xs ys) (k : Reach gs ys zs) : Reach gs xs zs := by
  induction k with
  | refl => exact h
  | step _ ha ih => exact Reach.step ih ha

/-- Ein einzelner Zug. -/
theorem Reach.single {a : Images} (ha : a ∈ gs) : Reach gs xs (substW xs a) :=
  Reach.step Reach.refl ha

/-- Mehr Züge erreichen mindestens dieselben Listen. -/
theorem Reach.mono (hsub : ∀ a ∈ gs, a ∈ hs) (h : Reach gs xs ys) : Reach hs xs ys := by
  induction h with
  | refl => exact Reach.refl
  | step _ ha ih => exact Reach.step ih (hsub _ ha)

/-- Homomorphismen erhalten Erreichbarkeit. -/
theorem Reach.map (π : G →* H) (h : Reach gs xs ys) :
    Reach gs (xs.map π) (ys.map π) := by
  induction h with
  | refl => exact Reach.refl
  | step _ ha ih =>
    rw [substW_map]
    exact Reach.step ih ha

/-- Bestehen alle Züge die Prüfungen, so bleibt man innerhalb der
Präsentationen des Codes. -/
theorem Reach.present
    (hgs : ∀ a ∈ gs, isMap rs rs a = true ∧ ∃ pre : Images, covers rs a pre = true)
    (hp : Presents rs xs) (h : Reach gs xs ys) : Presents rs ys := by
  induction h with
  | refl => exact hp
  | step _ ha ih =>
    obtain ⟨hm, pre, hc⟩ := hgs _ ha
    exact presents_substW ih rfl hm hc

end Gruppen2048.PC.Mark
